module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.FeynmanKacCoords

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spatial Muller's Ratchet: Fisher–KPP Net Growth, Uniform Hölder, and Exponential Growth

Fisher–KPP net-growth helpers (`netGrowthMax_pos`, `netGrowthMin_neg`,
`netGrowthEquilibrium_mem_Ioo`, `netGrowthRate_eval_eq_zero`, `netGrowthRate_pos_on_Ico_eq`,
`netGrowthMinSub_pos`, `exists_netGrowthMinSub_gt`, `criticalSpeed_pos`, `criticalSpeed_sq`),
uniform-in-time spatial Hölder continuity for $u_0(t, \cdot)$ (Lemma 7.8), and exponential growth
of $u_0$ up to $(U_{\mathrm{eq}} - \delta)/(1 + A)$ (Lemma 7.9) (`arXiv:2607.12864`).

## Main declarations

* `netGrowthMax_pos`, `netGrowthMin_neg`, `netGrowthEquilibrium_mem_Ioo`,
  `netGrowthRate_eval_eq_zero`, `netGrowthRate_pos_on_Ico_eq`, `netGrowthMinSub_pos`,
  `netGrowthMinSub_le_netGrowthRate`, `exists_netGrowthMinSub_gt`, `criticalSpeed_pos`,
  `criticalSpeed_sq`: properties of $H_{\min}, H_{\max}, U_{\mathrm{eq}}, H_{\min,\delta}$, and
  the Fisher–KPP critical spreading speed $c^*$.
* `u_zero_holder_uniform_time`: Lemma 7.8, uniform-in-time Hölder regularity of $u_0(t, \cdot)$.
* `u_zero_exponential_growth`: Lemma 7.9, exponential growth of $u_0$ from any small positive
  threshold $z < u_0(T, x)$ to $(U_{\mathrm{eq}} - \delta)/(1 + A)$ within a logarithmic horizon.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_min_max_difference_polynomial}`,
    `\label{Paper02_min_max_difference_polynomial_ii}`,
    `\label{Paper02_equilibrium_value_general_PDE}`,
    `\label{Paper02_level_set_positive_difference_birth_death_rates}`,
    `\label{Paper02_speed_Fisher_KPP_case_specific_constant}`: net-growth and speed helpers.
  * `\label{Paper02_coordinate-wise_uniform_continuity}`: `u_zero_holder_uniform_time`.
  * `\label{Paper02_exponential_growth}`: `u_zero_exponential_growth`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Fisher–KPP Net-Growth and Critical-Speed Helpers -/

private lemma continuous_netGrowthRate (qPos qNeg : Polynomial ℝ) (μ : ℝ) :
    Continuous (netGrowthRate qPos qNeg μ) := by
  rw [funext (netGrowthRate_def qPos qNeg μ)]
  exact (continuous_const.mul qPos.continuous).sub qNeg.continuous

private lemma netGrowthRate_one_neg {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) :
    netGrowthRate qPos qNeg μ 1 < 0 := by
  rw [netGrowthRate_apply, hmono.eval_one_eq]
  have hq1 : 0 < qNeg.eval 1 :=
    hmono.eval_one_eq ▸ hmono.pos_on_Icc 1 ⟨zero_le_one, le_rfl⟩
  have heq : (1 - μ) * qNeg.eval 1 - qNeg.eval 1 = -(μ * qNeg.eval 1) := by ring
  rw [heq]
  exact neg_neg_of_pos (mul_pos hmono.mu_mem.1 hq1)

/-- Positivity of $H_{\max} = (1 - \mu) q_+(0) - q_-(0)$ under monostability. -/
theorem netGrowthMax_pos {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) : 0 < netGrowthMax qPos qNeg μ := by
  rw [netGrowthMax_def, netGrowthRate_apply]
  exact hmono.net_zero_pos

/-- Negativity of $H_{\min} = \min_{U \in [0, 1]} ((1 - \mu) q_+(U) - q_-(U))$ under
monostability. -/
theorem netGrowthMin_neg {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) : netGrowthMin qPos qNeg μ < 0 := by
  rw [netGrowthMin_def]
  have hbdd : BddBelow (netGrowthRate qPos qNeg μ '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (continuous_netGrowthRate qPos qNeg μ)).bddBelow
  have hle : sInf (netGrowthRate qPos qNeg μ '' Icc (0 : ℝ) 1) ≤ netGrowthRate qPos qNeg μ 1 :=
    csInf_le hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact hle.trans_lt (netGrowthRate_one_neg hmono)

/-- Pointwise lower bound $H_{\min} \le (1 - \mu) q_+(U) - q_-(U)$ for $U \in [0, 1]$. -/
theorem netGrowthMin_le_netGrowthRate (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    netGrowthMin qPos qNeg μ ≤ netGrowthRate qPos qNeg μ u := by
  rw [netGrowthMin_def]
  exact csInf_le
    (isCompact_Icc.image (continuous_netGrowthRate qPos qNeg μ)).bddBelow ⟨u, hu, rfl⟩

/-- Fisher–KPP upper bound $(1 - \mu) q_+(U) - q_-(U) \le H_{\max}$ for $U \in [0, 1]$. -/
theorem netGrowthRate_le_netGrowthMax {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hfkpp : IsFisherKPPReaction s qPos qNeg μ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    netGrowthRate qPos qNeg μ u ≤ netGrowthMax qPos qNeg μ := by
  rw [netGrowthMax_def, netGrowthRate_apply, netGrowthRate_apply]
  exact hfkpp.fisher_kpp u hu

private lemma exists_zero_netGrowthRate_Ioo {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) :
    ∃ u₀ ∈ Ioo (0 : ℝ) 1, netGrowthRate qPos qNeg μ u₀ = 0 := by
  have h0 : 0 < netGrowthRate qPos qNeg μ 0 := netGrowthMax_pos hmono
  have h1 : netGrowthRate qPos qNeg μ 1 < 0 := netGrowthRate_one_neg hmono
  have him : (0 : ℝ) ∈ Icc (netGrowthRate qPos qNeg μ 1) (netGrowthRate qPos qNeg μ 0) :=
    ⟨h1.le, h0.le⟩
  obtain ⟨u₀, hu₀_Icc, hu₀_eq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_netGrowthRate qPos qNeg μ).continuousOn him
  have hu₀_ne0 : u₀ ≠ 0 := fun h ↦ by rw [h] at hu₀_eq; linarith
  have hu₀_ne1 : u₀ ≠ 1 := fun h ↦ by rw [h] at hu₀_eq; linarith
  exact ⟨u₀, ⟨lt_of_le_of_ne hu₀_Icc.1 hu₀_ne0.symm, lt_of_le_of_ne hu₀_Icc.2 hu₀_ne1⟩, hu₀_eq⟩

private lemma netGrowthEquilibrium_mem_set {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) :
    0 ≤ netGrowthEquilibrium qPos qNeg μ ∧
      netGrowthRate qPos qNeg μ (netGrowthEquilibrium qPos qNeg μ) = 0 := by
  let S : Set ℝ := {u : ℝ | 0 ≤ u ∧ netGrowthRate qPos qNeg μ u = 0}
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_zero_netGrowthRate_Ioo hmono
  have hS_ne : S.Nonempty := ⟨u₀, hu₀.1.le, hu₀_eq⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isClosed_singleton.preimage (continuous_netGrowthRate qPos qNeg μ))
  rw [netGrowthEquilibrium_def]
  exact hS_closed.csInf_mem hS_ne hS_bdd

/-- The smallest non-negative equilibrium $U_{\mathrm{eq}}$ satisfies
$(1 - \mu) q_+(U_{\mathrm{eq}}) - q_-(U_{\mathrm{eq}}) = 0$. -/
theorem netGrowthRate_eval_eq_zero {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) :
    netGrowthRate qPos qNeg μ (netGrowthEquilibrium qPos qNeg μ) = 0 :=
  (netGrowthEquilibrium_mem_set hmono).2

/-- The smallest equilibrium $U_{\mathrm{eq}}$ lies strictly in $(0, 1)$. -/
theorem netGrowthEquilibrium_mem_Ioo {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) :
    netGrowthEquilibrium qPos qNeg μ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, heq⟩ := netGrowthEquilibrium_mem_set hmono
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := exists_zero_netGrowthRate_Ioo hmono
  have hne0 : netGrowthEquilibrium qPos qNeg μ ≠ 0 := fun h ↦ by
    rw [h, ← netGrowthMax_def] at heq
    exact (netGrowthMax_pos hmono).ne' heq
  have hle_u₀ : netGrowthEquilibrium qPos qNeg μ ≤ u₀ := by
    rw [netGrowthEquilibrium_def]
    exact csInf_le ⟨0, fun _ hw ↦ hw.1⟩ ⟨hu₀.1.le, hu₀_eq⟩
  exact ⟨lt_of_le_of_ne h0 hne0.symm, hle_u₀.trans_lt hu₀.2⟩

/-- Strict positivity $(1 - \mu) q_+(U) - q_-(U) > 0$ on $[0, U_{\mathrm{eq}})$. -/
theorem netGrowthRate_pos_on_Ico_eq {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (netGrowthEquilibrium qPos qNeg μ)) :
    0 < netGrowthRate qPos qNeg μ u := by
  by_contra hle
  push Not at hle
  have h0 : 0 < netGrowthRate qPos qNeg μ 0 := netGrowthMax_pos hmono
  obtain ⟨w, hw_Icc, hw_eq⟩ := intermediate_value_Icc' hu.1
    (continuous_netGrowthRate qPos qNeg μ).continuousOn ⟨hle, h0.le⟩
  have hU_le : netGrowthEquilibrium qPos qNeg μ ≤ w := by
    rw [netGrowthEquilibrium_def]
    exact csInf_le ⟨0, fun _ hz ↦ hz.1⟩ ⟨hw_Icc.1, hw_eq⟩
  linarith [hw_Icc.2, hu.2]

/-- Strict positivity $(1 - \mu) q_+(U) - q_-(U) > 0$ on $(0, U_{\mathrm{eq}})$. -/
theorem netGrowthRate_pos_on_Ioo {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (netGrowthEquilibrium qPos qNeg μ)) :
    0 < netGrowthRate qPos qNeg μ u :=
  netGrowthRate_pos_on_Ico_eq hmono ⟨hu.1.le, hu.2⟩

/-- Lower bound $H_{\min,\delta} \le (1 - \mu) q_+(U) - q_-(U)$ for
$U \in [0, U_{\mathrm{eq}} - \delta]$. -/
theorem netGrowthMinSub_le_netGrowthRate (qPos qNeg : Polynomial ℝ) (μ δ : ℝ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (netGrowthEquilibrium qPos qNeg μ - δ)) :
    netGrowthMinSub qPos qNeg μ δ ≤ netGrowthRate qPos qNeg μ u := by
  rw [netGrowthMinSub_def]
  exact csInf_le
    (isCompact_Icc.image (continuous_netGrowthRate qPos qNeg μ)).bddBelow ⟨u, hu, rfl⟩

/-- Positivity of $H_{\min,\delta} = \min_{U \in [0, U_{\mathrm{eq}} - \delta]}
((1 - \mu) q_+(U) - q_-(U))$ for $\delta \in (0, U_{\mathrm{eq}})$. -/
theorem netGrowthMinSub_pos {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (netGrowthEquilibrium qPos qNeg μ)) :
    0 < netGrowthMinSub qPos qNeg μ δ := by
  have hsub : 0 ≤ netGrowthEquilibrium qPos qNeg μ - δ := sub_nonneg.mpr hδ.2.le
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hsub⟩
    (continuous_netGrowthRate qPos qNeg μ).continuousOn
  have hle : netGrowthRate qPos qNeg μ u₀ ≤ netGrowthMinSub qPos qNeg μ δ := by
    rw [netGrowthMinSub_def]
    refine le_csInf ⟨_, 0, ⟨le_rfl, hsub⟩, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hu₀_min hv
  exact (netGrowthRate_pos_on_Ico_eq hmono
    ⟨hu₀_mem.1, by linarith [hu₀_mem.2, hδ.1]⟩).trans_le hle

/-- Squared critical speed identity $(c^*)^2 = 2 m H_{\max}$. -/
theorem criticalSpeed_sq {m : ℝ} (hm : 0 ≤ m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) :
    (criticalSpeed m qPos qNeg μ) ^ 2 = 2 * m * netGrowthMax qPos qNeg μ := by
  rw [criticalSpeed_def, netGrowthMax_def, netGrowthRate_apply]
  exact Real.sq_sqrt (mul_nonneg (mul_nonneg two_pos.le hm) hmono.net_zero_pos.le)

/-- Strict positivity of the critical spreading speed $c^* > 0$. -/
theorem criticalSpeed_pos {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) : 0 < criticalSpeed m qPos qNeg μ := by
  rw [criticalSpeed_def]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hm) hmono.net_zero_pos)

/-- For any subcritical speed $c \in (0, c^*)$, there exists $\delta \in (0, U_{\mathrm{eq}})$
with $c^2 / (2 m) < H_{\min,\delta}$. -/
theorem exists_netGrowthMinSub_gt {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (criticalSpeed m qPos qNeg μ)) :
    ∃ δ ∈ Ioo (0 : ℝ) (netGrowthEquilibrium qPos qNeg μ),
      c ^ 2 / (2 * m) < netGrowthMinSub qPos qNeg μ δ := by
  let Ueq := netGrowthEquilibrium qPos qNeg μ
  have hUeq_pos : 0 < Ueq := (netGrowthEquilibrium_mem_Ioo hmono).1
  have hcsq_lt : c ^ 2 < (criticalSpeed m qPos qNeg μ) ^ 2 :=
    sq_lt_sq' (by linarith [hc.1, hc.2]) hc.2
  have hc0_lt : c ^ 2 / (2 * m) < netGrowthRate qPos qNeg μ 0 := by
    rw [← netGrowthMax_def, ← mul_div_cancel_left₀ (netGrowthMax qPos qNeg μ) (by positivity :
      (2 * m : ℝ) ≠ 0), ← criticalSpeed_sq hm.le hmono]
    exact div_lt_div_of_pos_right hcsq_lt (by positivity)
  have hcont0 : ContinuousAt (netGrowthRate qPos qNeg μ) 0 :=
    (continuous_netGrowthRate qPos qNeg μ).continuousAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont0
    ((netGrowthRate qPos qNeg μ 0 - c ^ 2 / (2 * m)) / 2) (by linarith)
  let u₁ : ℝ := min (r / 2) (Ueq / 2)
  have hu₁_pos : 0 < u₁ := lt_min (half_pos hr_pos) (half_pos hUeq_pos)
  have hu₁_lt_Ueq : u₁ < Ueq := (min_le_right _ _).trans_lt (half_lt_self hUeq_pos)
  let δ : ℝ := Ueq - u₁
  have hδ_mem : δ ∈ Ioo (0 : ℝ) Ueq := ⟨sub_pos.mpr hu₁_lt_Ueq, sub_lt_self Ueq hu₁_pos⟩
  refine ⟨δ, hδ_mem, ?_⟩
  have hsub : Ueq - δ = u₁ := by dsimp [δ]; ring
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, sub_nonneg.mpr
    hδ_mem.2.le⟩ (continuous_netGrowthRate qPos qNeg μ).continuousOn
  have hle_min : netGrowthRate qPos qNeg μ u₀ ≤ netGrowthMinSub qPos qNeg μ δ := by
    rw [netGrowthMinSub_def]
    refine le_csInf ⟨_, 0, ⟨le_rfl, sub_nonneg.mpr hδ_mem.2.le⟩, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hu₀_min hv
  have hu₀_dist : dist u₀ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu₀_mem.1]
    exact hu₀_mem.2.trans_lt (hsub ▸ (min_le_left _ _).trans_lt (half_lt_self hr_pos))
  have hval := hr hu₀_dist
  rw [Real.dist_eq] at hval
  have hgt : c ^ 2 / (2 * m) < netGrowthRate qPos qNeg μ u₀ := by linarith [(abs_lt.mp hval).1]
  exact hgt.trans_le hle_min

/-! ### 2. Lemma 7.8: Uniform-in-Time Spatial Hölder Continuity for $u_0$ -/

private lemma gaussianKernel_le_of_sq_le {m τ a b : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (h : b ^ 2 ≤ a ^ 2) : gaussianKernel m τ a ≤ gaussianKernel m τ b := by
  rw [gaussianKernel_def, gaussianKernel_def]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right h (by positivity)

private lemma integral_posPart_gaussianKernel_sub_le {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (x y : ℝ) :
    ∫ w : ℝ, max (gaussianKernel m τ (x - w) - gaussianKernel m τ (y - w)) 0 ≤
      |x - y| / √(2 * π * m * τ) := by
  wlog hxy : x ≤ y generalizing x y
  · have hswap : ∫ w : ℝ, max (gaussianKernel m τ (x - w) - gaussianKernel m τ (y - w)) 0 =
        ∫ w : ℝ, max (gaussianKernel m τ (y - w) - gaussianKernel m τ (x - w)) 0 := by
      have hrefl := integral_sub_left_eq_self
        (fun w : ℝ ↦ max (gaussianKernel m τ (x - w) - gaussianKernel m τ (y - w)) 0)
        volume (x + y)
      rw [← hrefl]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [show x - (x + y - w) = -(y - w) by ring, show y - (x + y - w) = -(x - w) by ring,
        gaussianKernel_neg, gaussianKernel_neg]
    rw [hswap, abs_sub_comm]
    exact this y x (le_of_not_ge hxy)
  let r : ℝ := (y - x) / 2
  let mid : ℝ := (x + y) / 2
  have hr_nn : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxy) two_pos.le
  have hshift := integral_add_right_eq_self
    (fun w : ℝ ↦ max (gaussianKernel m τ (x - w) - gaussianKernel m τ (y - w)) 0)
    (μ := volume) mid
  have hrew : (∫ w : ℝ, max (gaussianKernel m τ (x - w) - gaussianKernel m τ (y - w)) 0) =
      ∫ w : ℝ, max (gaussianKernel m τ (w + r) - gaussianKernel m τ (w - r)) 0 := by
    rw [← hshift]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [show x - (w + mid) = -(w + r) by dsimp [r, mid]; ring,
      show y - (w + mid) = -(w - r) by dsimp [r, mid]; ring,
      gaussianKernel_neg, gaussianKernel_neg]
  rw [hrew]
  have hcompl : ∀ w ∈ (Iic (0 : ℝ))ᶜ,
      max (gaussianKernel m τ (w + r) - gaussianKernel m τ (w - r)) 0 = 0 := by
    intro w hw
    have hw_pos : 0 < w := mem_Ioi.mp (by simpa [compl_Iic] using hw)
    exact max_eq_right (sub_nonpos.mpr (gaussianKernel_le_of_sq_le hm hτ (by nlinarith)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hint_Iic :
      (∫ w in Iic (0 : ℝ), max (gaussianKernel m τ (w + r) - gaussianKernel m τ (w - r)) 0) =
        ∫ w in Iic (0 : ℝ), (gaussianKernel m τ (w + r) - gaussianKernel m τ (w - r)) := by
    refine setIntegral_congr_fun measurableSet_Iic fun w hw ↦ ?_
    exact max_eq_left (sub_nonneg.mpr (gaussianKernel_le_of_sq_le hm hτ (by
      nlinarith [mem_Iic.mp hw])))
  have hp_int := integrable_gaussianKernel hm hτ
  have hi1 : IntegrableOn (fun w : ℝ ↦ gaussianKernel m τ (w + r)) (Iic 0) :=
    (hp_int.comp_add_right r).integrableOn
  have hi2 : IntegrableOn (fun w : ℝ ↦ gaussianKernel m τ (w - r)) (Iic 0) :=
    (hp_int.comp_sub_right r).integrableOn
  rw [hint_Iic, integral_sub hi1 hi2]
  have hshift1 : (∫ w in Iic (0 : ℝ), gaussianKernel m τ (w + r)) =
      ∫ u in Iic r, gaussianKernel m τ u := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_add_right_eq_self ((Iic r).indicator (gaussianKernel m τ)) r]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    by_cases hw : w ≤ 0
    · have hw' : w + r ≤ r := by linarith
      simp [mem_Iic.mpr hw, mem_Iic.mpr hw']
    · have hw' : ¬ w + r ≤ r := by linarith
      simp [hw, hw']
  have hshift2 : (∫ w in Iic (0 : ℝ), gaussianKernel m τ (w - r)) =
      ∫ u in Iic (-r), gaussianKernel m τ u := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_sub_right_eq_self ((Iic (-r)).indicator (gaussianKernel m τ)) r]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    by_cases hw : w ≤ 0
    · have hw' : w - r ≤ -r := by linarith
      simp [mem_Iic.mpr hw, mem_Iic.mpr hw']
    · have hw' : ¬ w - r ≤ -r := by linarith
      simp [hw, hw']
  rw [hshift1, hshift2]
  have hunion : Iic r = Iic (-r) ∪ Ioc (-r) r := (Iic_union_Ioc_eq_Iic (by linarith)).symm
  rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hp_int.integrableOn hp_int.integrableOn, add_sub_cancel_left]
  refine (setIntegral_mono_on hp_int.integrableOn
    (integrableOn_const (C := 1 / √(2 * π * m * τ)) measure_Ioc_lt_top.ne) measurableSet_Ioc
    fun u _ ↦ gaussianKernel_le_inv_sqrt hm hτ u).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith : -r ≤ r), smul_eq_mul,
    show r - -r = |x - y| by
      dsimp [r]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]; ring,
    mul_one_div]

private lemma u_zero_sub_le_holder {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hfkpp : IsFisherKPPReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t ≥ (1 : ℝ), ∀ x y : ℝ,
      |x - y| ≤ ε ^ 3 →
        continuousMildSolution m s qPos qNeg μ f t x 0 -
          continuousMildSolution m s qPos qNeg μ f t y 0 ≤ ε := by
  have hmono := hfkpp.monostable; have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem; have hfi := hf.initial
  let Hmin := netGrowthMin qPos qNeg μ; let Hmax := netGrowthMax qPos qNeg μ
  let C : ℝ := exp Hmax * (1 / √(2 * π * m) + (Hmax - Hmin))
  have hHmax_pos : 0 < Hmax := netGrowthMax_pos hmono
  have hHmin_neg : Hmin < 0 := netGrowthMin_neg hmono
  have hH_diff : 0 < Hmax - Hmin := sub_pos.mpr (hHmin_neg.trans hHmax_pos)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨min 1 (1 / C), lt_min zero_lt_one (one_div_pos.mpr hC_pos),
    fun ε hε t ht x y hxy ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
  have hε_leC : ε ≤ 1 / C := (hε.2.trans_le (min_le_right _ _)).le
  have hτ_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hτ_le1 : ε ^ 2 ≤ 1 := by nlinarith
  have hτ_mem : ε ^ 2 ∈ Icc (0 : ℝ) t := ⟨hτ_pos.le, hτ_le1.trans ht⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hTt_pos : 0 < t - ε ^ 2 := by nlinarith
  let u := continuousMildSolution m s qPos qNeg μ f; let g : ℝ → ℝ := fun w ↦ u (t - ε ^ 2) w 0
  have hg_cont : Continuous g :=
    ((continuousMildSolution_contDiff_coord hm hs hq hμ hfi 0).contDiff_space
      _ hTt_pos).continuous
  have hg_nn : ∀ w : ℝ, 0 ≤ g w :=
    fun w ↦ continuousMildSolution_nonneg hm hs hq hμ hfi hTt_pos.le w 0
  have hg_le1 : ∀ w : ℝ, g w ≤ 1 := fun w ↦
    (apply_le_norm_lp_one _ 0).trans (continuousMildSolution_norm_le_one hm hmono hf hTt_pos w)
  have hg_bdd : ∀ w : ℝ, |g w| ≤ 1 := fun w ↦ by rw [abs_of_nonneg (hg_nn w)]; exact hg_le1 w
  let E : ℝ → ℝ := fun z ↦ ∫ w : ℝ, gaussianKernel m (ε ^ 2) (z - w) * g w
  have hE_eq (z : ℝ) :
      ∫ ω, g (brownianCoord (ε ^ 2) ω) ∂brownianMeasure m z = E z := by
    rw [integral_brownianCoord_eq_heatSemigroupReal hm hτ_pos.le z
      hg_cont.stronglyMeasurable.aestronglyMeasurable, heatSemigroupReal_of_pos hτ_pos]
  have hE_nn (z : ℝ) : 0 ≤ E z :=
    integral_nonneg fun w ↦ mul_nonneg (gaussianKernel_nonneg _ _ _) (hg_nn w)
  have hE_le1 (z : ℝ) : E z ≤ 1 := by
    refine (integral_mono (integrable_gaussianKernel_mul hm hτ_pos
      hg_cont.stronglyMeasurable.aestronglyMeasurable (.of_forall hg_bdd) z)
      (integrable_gaussianKernel_sub hm hτ_pos z) fun w ↦ ?_).trans_eq
      (integral_gaussianKernel_sub hm hτ_pos z)
    exact mul_le_of_le_one_right (gaussianKernel_nonneg _ _ _) (hg_le1 w)
  have hu_bounds (z : ℝ) :
      exp (ε ^ 2 * Hmin) * E z ≤ u t z 0 ∧ u t z 0 ≤ exp (ε ^ 2 * Hmax) * E z := by
    have hfk := feynman_kac_u_zero hm hs hq hμ hfi (T := t) (t := ε ^ 2) ht_pos.le hτ_mem z
    rw [← hE_eq z, ← integral_const_mul, ← integral_const_mul]
    have hint_g : Integrable (fun ω ↦ g (brownianCoord (ε ^ 2) ω)) (brownianMeasure m z) :=
      (integrable_const (1 : ℝ)).mono'
        (hg_cont.measurable.comp (measurable_brownianCoord _)).aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
    have hint_fk : Integrable (fun ω ↦ g (brownianCoord (ε ^ 2) ω) * exp (∫ τ in Icc (0 : ℝ)
        (ε ^ 2), netGrowthRate qPos qNeg μ ‖u (t - τ) (brownianCoord τ ω)‖))
        (brownianMeasure m z) :=
      integrable_bdd_exp_netGrowth hm hs hq hμ hfi (T := t) (t := ε ^ 2) ht_pos
        ⟨hτ_pos.le, by linarith⟩ z hg_cont zero_le_one hg_bdd
    have hpot (ω : C(ℝ≥0, ℝ)) :
        ε ^ 2 * Hmin ≤ ∫ τ in Icc (0 : ℝ) (ε ^ 2),
          netGrowthRate qPos qNeg μ ‖u (t - τ) (brownianCoord τ ω)‖ ∧
        (∫ τ in Icc (0 : ℝ) (ε ^ 2),
          netGrowthRate qPos qNeg μ ‖u (t - τ) (brownianCoord τ ω)‖) ≤ ε ^ 2 * Hmax := by
      have hint_path := integrableOn_netGrowth_fkPot hm hs hq hμ hfi (T := t) (t := ε ^ 2)
        ht_pos hτ_mem ω
      have hae : ∀ᵐ τ : ℝ ∂volume.restrict (Icc (0 : ℝ) (ε ^ 2)),
          Hmin ≤ netGrowthRate qPos qNeg μ ‖u (t - τ) (brownianCoord τ ω)‖ ∧
          netGrowthRate qPos qNeg μ ‖u (t - τ) (brownianCoord τ ω)‖ ≤ Hmax := by
        rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
        refine (ae_restrict_mem measurableSet_Ico).mono fun τ hτ ↦ ?_
        have hu_mem : ‖u (t - τ) (brownianCoord τ ω)‖ ∈ Icc (0 : ℝ) 1 :=
          ⟨norm_nonneg _, continuousMildSolution_norm_le_one hm hmono hf
            (sub_pos.mpr (hτ.2.trans_le hτ_mem.2)) _⟩
        exact ⟨netGrowthMin_le_netGrowthRate qPos qNeg μ hu_mem,
          netGrowthRate_le_netGrowthMax hfkpp hu_mem⟩
      have hc1 : IntegrableOn (fun _ : ℝ ↦ Hmin) (Icc (0 : ℝ) (ε ^ 2)) volume :=
        integrableOn_const isCompact_Icc.measure_lt_top.ne
      have hc2 : IntegrableOn (fun _ : ℝ ↦ Hmax) (Icc (0 : ℝ) (ε ^ 2)) volume :=
        integrableOn_const isCompact_Icc.measure_lt_top.ne
      have hi1 := integral_mono_ae hc1 hint_path (hae.mono fun _ h ↦ h.1)
      have hi2 := integral_mono_ae hint_path hc2 (hae.mono fun _ h ↦ h.2)
      rw [setIntegral_const, Real.volume_real_Icc_of_le hτ_pos.le, sub_zero,
        smul_eq_mul] at hi1 hi2
      exact ⟨hi1, hi2⟩
    refine ⟨?_, ?_⟩
    · rw [hfk]
      refine integral_mono_ae (hint_g.const_mul _) hint_fk (.of_forall fun ω ↦ ?_)
      exact (mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hpot ω).1) (hg_nn _))
    · rw [hfk]
      refine integral_mono_ae hint_fk (hint_g.const_mul _) (.of_forall fun ω ↦ ?_)
      exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hpot ω).2) (hg_nn _)).trans_eq
        (mul_comm _ _)
  have hEx_sub_Ey : E x - E y ≤ ε ^ 2 / √(2 * π * m) := by
    have hix := integrable_gaussianKernel_mul hm hτ_pos
      hg_cont.stronglyMeasurable.aestronglyMeasurable (.of_forall hg_bdd) x
    have hiy := integrable_gaussianKernel_mul hm hτ_pos
      hg_cont.stronglyMeasurable.aestronglyMeasurable (.of_forall hg_bdd) y
    have hpos_int : Integrable (fun w : ℝ ↦
        max (gaussianKernel m (ε ^ 2) (x - w) - gaussianKernel m (ε ^ 2) (y - w)) 0) volume := by
      refine (integrable_gaussianKernel_sub hm hτ_pos x).mono'
        (((continuous_gaussianKernel hm hτ_pos).comp (continuous_const.sub continuous_id)).sub
          ((continuous_gaussianKernel hm hτ_pos).comp (continuous_const.sub continuous_id)) |>.max
          continuous_const).stronglyMeasurable.aestronglyMeasurable (.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (gaussianKernel_nonneg _ _ _)) (gaussianKernel_nonneg _ _ _)
    have hdiff : E x - E y ≤ ∫ w : ℝ,
        max (gaussianKernel m (ε ^ 2) (x - w) - gaussianKernel m (ε ^ 2) (y - w)) 0 := by
      dsimp only [E]; rw [← integral_sub hix hiy]
      refine integral_mono (hix.sub hiy) hpos_int fun w ↦ ?_
      rw [← sub_mul]
      by_cases hd : 0 ≤ gaussianKernel m (ε ^ 2) (x - w) - gaussianKernel m (ε ^ 2) (y - w)
      · rw [max_eq_left hd]
        exact mul_le_of_le_one_right hd (hg_le1 w)
      · push Not at hd
        rw [max_eq_right hd.le]
        exact mul_nonpos_of_nonpos_of_nonneg hd.le (hg_nn w)
    have hkern := integral_posPart_gaussianKernel_sub_le hm hτ_pos x y
    have hsqrt_eq : √(2 * π * m * ε ^ 2) = √(2 * π * m) * ε := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε_pos.le]
    rw [hsqrt_eq] at hkern
    have hdiv_le : |x - y| / (√(2 * π * m) * ε) ≤ ε ^ 2 / √(2 * π * m) := by
      calc |x - y| / (√(2 * π * m) * ε)
          ≤ ε ^ 3 / (√(2 * π * m) * ε) := div_le_div_of_nonneg_right hxy (by positivity)
        _ = ε ^ 2 / √(2 * π * m) := by field_simp [hε_pos.ne']
    exact hdiff.trans (hkern.trans hdiv_le)
  have hexp_max_le : exp (ε ^ 2 * Hmax) ≤ exp Hmax :=
    exp_le_exp.mpr (mul_le_of_le_one_left hHmax_pos.le hτ_le1)
  have hexp_diff_le : exp (ε ^ 2 * Hmax) - exp (ε ^ 2 * Hmin) ≤
      exp Hmax * (ε ^ 2 * (Hmax - Hmin)) := by
    have hfac : exp (ε ^ 2 * Hmax) - exp (ε ^ 2 * Hmin) =
        exp (ε ^ 2 * Hmax) * (1 - exp (-(ε ^ 2 * (Hmax - Hmin)))) := by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
    rw [hfac]
    have h1exp : 1 - exp (-(ε ^ 2 * (Hmax - Hmin))) ≤ ε ^ 2 * (Hmax - Hmin) := by
      linarith [add_one_le_exp (-(ε ^ 2 * (Hmax - Hmin)))]
    exact mul_le_mul hexp_max_le h1exp (sub_nonneg.mpr (exp_le_one_iff.mpr (by
      have : 0 ≤ ε ^ 2 * (Hmax - Hmin) := by nlinarith
      linarith))) (exp_pos _).le
  have h1 : u t x 0 - u t y 0 ≤
      exp (ε ^ 2 * Hmax) * (E x - E y) + (exp (ε ^ 2 * Hmax) - exp (ε ^ 2 * Hmin)) * E y := by
    linarith [(hu_bounds x).2, (hu_bounds y).1]
  have hterm1 : exp (ε ^ 2 * Hmax) * (E x - E y) ≤ exp Hmax * (ε ^ 2 / √(2 * π * m)) := by
    by_cases hE : 0 ≤ E x - E y
    · exact mul_le_mul hexp_max_le hEx_sub_Ey hE (exp_pos _).le
    · push Not at hE
      exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hE.le).trans (by positivity)
  have hterm2 : (exp (ε ^ 2 * Hmax) - exp (ε ^ 2 * Hmin)) * E y ≤
      exp Hmax * (ε ^ 2 * (Hmax - Hmin)) :=
    (mul_le_of_le_one_right (sub_nonneg.mpr (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le))) (hE_le1 y)).trans hexp_diff_le
  have hquad : u t x 0 - u t y 0 ≤ C * ε ^ 2 := by
    have : exp Hmax * (ε ^ 2 / √(2 * π * m)) + exp Hmax * (ε ^ 2 * (Hmax - Hmin)) =
        C * ε ^ 2 := by dsimp [C]; ring
    linarith
  have hCε : C * ε ≤ 1 := (le_div_iff₀' hC_pos).mp hε_leC
  calc u t x 0 - u t y 0 ≤ C * ε ^ 2 := hquad
    _ = (C * ε) * ε := by ring
    _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hCε hε_pos.le
    _ = ε := one_mul ε

/-- **Lemma 7.8** (`\label{Paper02_coordinate-wise_uniform_continuity}`): uniform-in-time
spatial Hölder continuity of $u_0(t, \cdot)$ on $[1, \infty) \times \mathbb{R}$. -/
theorem u_zero_holder_uniform_time {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hfkpp : IsFisherKPPReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t ≥ (1 : ℝ), ∀ x y : ℝ,
      |x - y| ≤ ε ^ 3 →
        |continuousMildSolution m s qPos qNeg μ f t x 0 -
          continuousMildSolution m s qPos qNeg μ f t y 0| ≤ ε := by
  obtain ⟨ε₀, hε₀, hsub⟩ := u_zero_sub_le_holder hm hfkpp hf
  refine ⟨ε₀, hε₀, fun ε hε t ht x y hxy ↦ ?_⟩
  exact abs_sub_le_iff.mpr ⟨hsub ε hε t ht x y hxy, hsub ε hε t ht y x (by rwa [abs_sub_comm])⟩

/-! ### 3. Lemma 7.9: Exponential Growth of $u_0$ -/

private lemma measurableSet_centeredTube (x Δ R r : ℝ) :
    MeasurableSet {ω : C(ℝ≥0, ℝ) |
      (∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω - x| ≤ R) ∧ |brownianCoord Δ ω - x| ≤ r} := by
  have h1 : IsClosed {ω : C(ℝ≥0, ℝ) |
      ∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω - x| ≤ R} := by
    rw [show {ω : C(ℝ≥0, ℝ) | ∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω - x| ≤ R} =
      ⋂ τ ∈ Icc (0 : ℝ) Δ, {ω | |brownianCoord τ ω - x| ≤ R} by ext; simp]
    exact isClosed_biInter fun τ _ ↦
      isClosed_le (continuous_abs.comp ((continuous_brownianCoord τ).sub continuous_const))
        continuous_const
  exact h1.measurableSet.inter (isClosed_le
    (continuous_abs.comp ((continuous_brownianCoord Δ).sub continuous_const))
    continuous_const).measurableSet

private lemma brownianMeasure_tube_scale {m R Δ r : ℝ} (hm : 0 < m) (hR : 0 < R) :
    (brownianMeasure m 0).real
        {ω | (∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω| ≤ R) ∧ |brownianCoord Δ ω| ≤ r} =
      (brownianMeasure (m / R ^ 2) 0).real
        {ω | (∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω| ≤ 1) ∧
          |brownianCoord Δ ω| ≤ r / R} := by
  let S₀ : Set C(ℝ≥0, ℝ) :=
    {ω | (∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω| ≤ R) ∧ |brownianCoord Δ ω| ≤ r}
  let S₁ : Set C(ℝ≥0, ℝ) :=
    {ω | (∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω| ≤ 1) ∧ |brownianCoord Δ ω| ≤ r / R}
  have hS₀_meas : MeasurableSet S₀ := by simpa [S₀] using measurableSet_centeredTube 0 Δ R r
  have hS₁_meas : MeasurableSet S₁ := by simpa [S₁] using measurableSet_centeredTube 0 Δ 1 (r / R)
  have hsc (τ c : ℝ) (ω : C(ℝ≥0, ℝ)) :
      |brownianCoord τ (scaleShiftPath (m / R ^ 2) 0 ω)| ≤ c / R ↔
        |brownianCoord τ (scaleShiftPath m 0 ω)| ≤ c := by
    rw [brownianCoord_scaleShiftPath, brownianCoord_scaleShiftPath, zero_add, zero_add,
      Real.sqrt_div hm.le, Real.sqrt_sq hR.le, div_mul_eq_mul_div, abs_div, abs_of_pos hR,
      div_le_div_iff_of_pos_right hR]
  have hpre : scaleShiftPath m 0 ⁻¹' S₀ = scaleShiftPath (m / R ^ 2) 0 ⁻¹' S₁ := by
    ext ω; simp only [S₀, S₁, mem_preimage, mem_ofPred, hsc _ r, ← hsc _ R, div_self hR.ne']
  rw [brownianMeasure_def, brownianMeasure_def, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_scaleShiftPath m 0) hS₀_meas,
    Measure.map_apply (measurable_scaleShiftPath (m / R ^ 2) 0) hS₁_meas, hpre]

/-- **Lemma 7.9** (`\label{Paper02_exponential_growth}`): exponential growth of $u_0$ from any
small threshold $z \in (0, z^*)$ with $u_0(T, x) > z$ ($T \ge 1$) to height
$(U_{\mathrm{eq}} - \delta)/(1 + A)$ within space-time window
$[T, T + \tau \log(1/z)] \times [x - R, x + R]$. -/
theorem u_zero_exponential_growth {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hfkpp : IsFisherKPPReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    {A : ℝ} (hA_pos : 0 < A)
    (hA_equiv : ∀ T > 0, ∀ x : ℝ,
      ‖continuousMildSolution m s qPos qNeg μ f T x‖ ≤
        (1 + A) * continuousMildSolution m s qPos qNeg μ f T x 0)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (netGrowthEquilibrium qPos qNeg μ)) :
    ∃ τ > 0, ∃ R > 0, ∃ zStar > 0, ∀ z ∈ Ioo (0 : ℝ) zStar, ∀ T ≥ (1 : ℝ), ∀ x : ℝ,
      z < continuousMildSolution m s qPos qNeg μ f T x 0 →
        ∃ t ∈ Icc T (T + τ * Real.log (1 / z)), ∃ y ∈ Icc (x - R) (x + R),
          (netGrowthEquilibrium qPos qNeg μ - δ) / (1 + A) ≤
            continuousMildSolution m s qPos qNeg μ f t y 0 := by
  have hmono := hfkpp.monostable; have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem; have hfi := hf.initial
  let Ueq := netGrowthEquilibrium qPos qNeg μ; let Hδ := netGrowthMinSub qPos qNeg μ δ
  have hHδ_pos : 0 < Hδ := netGrowthMinSub_pos hmono hδ
  obtain ⟨ε₀, hε₀_pos, hholder⟩ := u_zero_holder_uniform_time hm hfkpp hf
  let R : ℝ := max 2 (√(π ^ 2 * m / (8 * Hδ)) + 1)
  have hR_pos : 0 < R := by positivity
  have hR_sq : π ^ 2 * m / (8 * Hδ) < R ^ 2 := by
    have hgt : √(π ^ 2 * m / (8 * Hδ)) < R := by
      linarith [le_max_right (2 : ℝ) (√(π ^ 2 * m / (8 * Hδ)) + 1)]
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (π ^ 2 * m / (8 * Hδ))]) hgt
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hgap_pos : 0 < 8 * Hδ - π ^ 2 * m / R ^ 2 := by
    rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hR_pos)]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * Hδ)] at hR_sq; linarith
  let τ : ℝ := max 1 (32 / (8 * Hδ - π ^ 2 * m / R ^ 2)) + 1
  have hτ_gt1 : 1 < τ := by
    dsimp [τ]; linarith [le_max_left 1 (32 / (8 * Hδ - π ^ 2 * m / R ^ 2))]
  have hτ_gt32 : 32 / (8 * Hδ - π ^ 2 * m / R ^ 2) < τ := by
    dsimp [τ]; linarith [le_max_right 1 (32 / (8 * Hδ - π ^ 2 * m / R ^ 2))]
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ_gt1
  obtain ⟨C₁, hC₁_pos, htube⟩ :=
    brownian_stay_unit_tube_lower_bound (by positivity : 0 < m / R ^ 2) zero_lt_one
  let a : ℝ := (-8 * τ * Hδ + π ^ 2 * m * τ / R ^ 2 + 32) / 8
  have ha_neg : a < 0 := by
    have hmul : 32 < τ * (8 * Hδ - π ^ 2 * m / R ^ 2) := (div_lt_iff₀ hgap_pos).mp hτ_gt32
    dsimp [a]; nlinarith [show τ * (8 * Hδ - π ^ 2 * m / R ^ 2) =
      8 * τ * Hδ - π ^ 2 * m * τ / R ^ 2 by ring]
  let p : ℝ := -a; have hp_pos : 0 < p := neg_pos.mpr ha_neg
  let M : ℝ := ((Ueq - δ) / (1 + A)) * (16 * R / C₁)
  have hM_pos : 0 < M := mul_pos (div_pos (sub_pos.mpr hδ.2) (by linarith)) (by positivity)
  let zStar : ℝ := min (min (2 * ε₀) (exp (-1))) (min 1 (M ^ (-1 / p)))
  have hzStar_pos : 0 < zStar := lt_min (lt_min (mul_pos two_pos hε₀_pos) (exp_pos _))
    (lt_min zero_lt_one (Real.rpow_pos_of_pos hM_pos _))
  refine ⟨τ, hτ_pos, R, hR_pos, zStar, hzStar_pos, fun z hz T hT x huz ↦ ?_⟩
  let u := continuousMildSolution m s qPos qNeg μ f; let Δ : ℝ := τ * Real.log (1 / z)
  have hz_pos : 0 < z := hz.1
  have hz_lt1 : z < 1 := hz.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_exp : z < exp (-1) := hz.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlog_gt1 : 1 < Real.log (1 / z) := by
    rw [one_div, Real.log_inv]
    have hlt := Real.log_lt_log hz_pos hz_exp; rw [Real.log_exp] at hlt; linarith
  have hΔ_gt1 : 1 < Δ := by dsimp [Δ]; nlinarith
  by_cases hcase2 : ∃ t ∈ Icc T (T + Δ), ∃ y ∈ Icc (x - R) (x + R), Ueq - δ ≤ ‖u t y‖
  · obtain ⟨t, ht, y, hy, hnorm⟩ := hcase2
    refine ⟨t, ht, y, hy, (div_le_iff₀ (by linarith : 0 < 1 + A)).mpr (hnorm.trans ?_)⟩
    rw [mul_comm]; exact hA_equiv t (zero_lt_one.trans_le (hT.trans ht.1)) y
  · push Not at hcase2
    refine ⟨T + Δ, ⟨by linarith, le_rfl⟩, x, ⟨by linarith, by linarith⟩, ?_⟩
    have hz2_mem : z / 2 ∈ Ioo (0 : ℝ) ε₀ :=
      ⟨half_pos hz_pos, by linarith [hz.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))]⟩
    have hu_ball : ∀ y ∈ Icc (x - z ^ 3 / 8) (x + z ^ 3 / 8), z / 2 ≤ u T y 0 := fun y hy ↦ by
      have hxy : |x - y| ≤ (z / 2) ^ 3 := by
        rw [show (z / 2) ^ 3 = z ^ 3 / 8 by ring, abs_sub_comm]
        exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      linarith [(abs_le.mp (hholder (z / 2) hz2_mem T hT x y hxy)).2]
    let E : Set C(ℝ≥0, ℝ) :=
      {ω | (∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω - x| ≤ R) ∧
        |brownianCoord Δ ω - x| ≤ z ^ 3 / 8}
    have hE_meas : MeasurableSet E := measurableSet_centeredTube x Δ R (z ^ 3 / 8)
    have hTΔ_pos : 0 < T + Δ := by linarith
    have hfk := feynman_kac_u_zero hm hs hq hμ hfi (T := T + Δ) (t := Δ) hTΔ_pos.le
      ⟨by linarith, by linarith⟩ x
    rw [show T + Δ - Δ = T by ring] at hfk
    let F : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ u T (brownianCoord Δ ω) 0 *
      exp (∫ s in Icc (0 : ℝ) Δ, netGrowthRate qPos qNeg μ ‖u (T + Δ - s) (brownianCoord s ω)‖)
    have huT_cont : Continuous (fun y : ℝ ↦ u T y 0) :=
      ((continuousMildSolution_contDiff_coord hm hs hq hμ hfi 0).contDiff_space T
        (zero_lt_one.trans_le hT)).continuous
    have hint_F : Integrable F (brownianMeasure m x) :=
      integrable_bdd_exp_netGrowth hm hs hq hμ hfi (T := T + Δ) (t := Δ) hTΔ_pos
        ⟨by linarith, by linarith⟩ x huT_cont zero_le_one fun y ↦ by
          rw [abs_of_nonneg (continuousMildSolution_nonneg hm hs hq hμ hfi
            (zero_lt_one.trans_le hT).le y 0)]
          exact (apply_le_norm_lp_one _ 0).trans (continuousMildSolution_norm_le_one hm hmono hf
            (zero_lt_one.trans_le hT) y)
    let c₀ : ℝ := (z / 2) * exp (Δ * Hδ); have hc₀_pos : 0 < c₀ := by positivity
    have hind_int : Integrable (fun ω ↦ c₀ * E.indicator (fun _ ↦ (1 : ℝ)) ω)
        (brownianMeasure m x) :=
      ((integrable_indicator_iff hE_meas).mpr (integrableOn_const (measure_ne_top _ _))).const_mul
        c₀
    have hmono_F : ∀ ω : C(ℝ≥0, ℝ), c₀ * E.indicator (fun _ ↦ (1 : ℝ)) ω ≤ F ω := fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω, mul_one]
        have hu_end : z / 2 ≤ u T (brownianCoord Δ ω) 0 :=
          hu_ball _ (abs_le.mp hω.2 |>.imp (fun h ↦ by linarith) (fun h ↦ by linarith))
        have hint_path := integrableOn_netGrowth_fkPot hm hs hq hμ hfi (T := T + Δ) (t := Δ)
          hTΔ_pos ⟨by linarith, by linarith⟩ ω
        have hae_path : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) Δ),
            Hδ ≤ netGrowthRate qPos qNeg μ ‖u (T + Δ - s) (brownianCoord s ω)‖ := by
          refine (ae_restrict_mem measurableSet_Icc).mono fun s hs_mem ↦ ?_
          have ht_mem : T + Δ - s ∈ Icc T (T + Δ) :=
            ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
          have hy_mem : brownianCoord s ω ∈ Icc (x - R) (x + R) := by
            have := abs_le.mp (hω.1 s hs_mem); exact ⟨by linarith, by linarith⟩
          exact netGrowthMinSub_le_netGrowthRate qPos qNeg μ δ
            ⟨norm_nonneg _, (hcase2 (T + Δ - s) ht_mem (brownianCoord s ω) hy_mem).le⟩
        have hint_ge := integral_mono_ae (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          hint_path hae_path
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : (0 : ℝ) ≤ Δ), sub_zero,
          smul_eq_mul] at hint_ge
        exact mul_le_mul hu_end (exp_le_exp.mpr hint_ge) (exp_pos _).le
          (continuousMildSolution_nonneg hm hs hq hμ hfi (zero_lt_one.trans_le hT).le _ 0)
      · rw [indicator_of_notMem hω, mul_zero]
        exact mul_nonneg (continuousMildSolution_nonneg hm hs hq hμ hfi
          (zero_lt_one.trans_le hT).le _ 0) (exp_pos _).le
    have hu_ge1 : c₀ * (brownianMeasure m x).real E ≤ u (T + Δ) x 0 := by
      have hi := integral_mono hind_int hint_F hmono_F
      rw [integral_const_mul, show (fun a ↦ E.indicator (fun _ ↦ (1 : ℝ)) a) =
        E.indicator 1 from rfl, integral_indicator_one hE_meas] at hi
      dsimp only [F, u] at hi ⊢; simp only [netGrowthRate_apply] at hi; rwa [← hfk] at hi
    have hE_eq_scale : (brownianMeasure m x).real E =
        (brownianMeasure (m / R ^ 2) 0).real
          {ω | (∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω| ≤ 1) ∧
            |brownianCoord Δ ω| ≤ z ^ 3 / (8 * R)} := by
      rw [brownianMeasure_real_eq_zero_add m x hE_meas]
      have hpre_eq : {ω : C(ℝ≥0, ℝ) | ContinuousMap.const ℝ≥0 x + ω ∈ E} =
          {ω | (∀ τ ∈ Icc (0 : ℝ) Δ, |brownianCoord τ ω| ≤ R) ∧
            |brownianCoord Δ ω| ≤ z ^ 3 / 8} := by ext ω; simp [E]
      rw [hpre_eq, brownianMeasure_tube_scale hm hR_pos,
        show z ^ 3 / 8 / R = z ^ 3 / (8 * R) by ring]
    have hr_le : z ^ 3 / (8 * R) ≤ 2 / 3 := by
      have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
      have hR_gt1 : 1 < R := by linarith [le_max_left 2 (√(π ^ 2 * m / (8 * Hδ)) + 1)]
      rw [div_le_iff₀ (by positivity)]; linarith
    have hr_mem : z ^ 3 / (8 * R) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hr_le.trans (by norm_num)⟩
    have hE_ge : C₁ * exp (-(π ^ 2 * (m / R ^ 2) * Δ) / 8) * (z ^ 3 / (8 * R)) ≤
        (brownianMeasure m x).real E := by
      rw [hE_eq_scale]
      simpa only [min_eq_left hr_le] using htube Δ hΔ_gt1.le (z ^ 3 / (8 * R)) hr_mem
    have hpow_eq : (z / 2) * exp (Δ * Hδ) *
        (C₁ * exp (-(π ^ 2 * (m / R ^ 2) * Δ) / 8) * (z ^ 3 / (8 * R))) =
        (C₁ / (16 * R)) * z ^ a := by
      have hexp_log : exp (Δ * Hδ) * exp (-(π ^ 2 * (m / R ^ 2) * Δ) / 8) =
          z ^ (a - 4) := by
        rw [← exp_add, Real.rpow_def_of_pos hz_pos]; congr 1
        have hlog : Real.log (1 / z) = -Real.log z := by rw [one_div, Real.log_inv]
        dsimp [Δ, a]; rw [hlog]; field_simp [hR_pos.ne']; ring
      calc (z / 2) * exp (Δ * Hδ) *
            (C₁ * exp (-(π ^ 2 * (m / R ^ 2) * Δ) / 8) * (z ^ 3 / (8 * R)))
          = (C₁ / (16 * R)) *
              (z ^ (4 : ℝ) * (exp (Δ * Hδ) * exp (-(π ^ 2 * (m / R ^ 2) * Δ) / 8))) := by
            norm_cast; ring
        _ = (C₁ / (16 * R)) * z ^ a := by
            rw [hexp_log, ← Real.rpow_add hz_pos, add_sub_cancel]
    have hz_pow_ge : M ≤ z ^ a := by
      have hz_p : z ^ p ≤ (M ^ (-1 / p)) ^ p := Real.rpow_le_rpow hz_pos.le
        (hz.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hp_pos.le
      rw [← Real.rpow_mul hM_pos.le, show (-1 / p) * p = -1 by field_simp [hp_pos.ne'],
        Real.rpow_neg_one] at hz_p
      have hz_inv : M ≤ (z ^ p)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hz_pos p)]
        have := mul_le_mul_of_nonneg_left hz_p hM_pos.le
        rwa [mul_inv_cancel₀ hM_pos.ne'] at this
      rwa [show a = -p by dsimp [p]; ring, Real.rpow_neg hz_pos.le]
    have hM_ge : (Ueq - δ) / (1 + A) ≤ (C₁ / (16 * R)) * z ^ a := by
      rw [show (Ueq - δ) / (1 + A) = (C₁ / (16 * R)) * M by
        dsimp [M]; field_simp [hC₁_pos.ne', hR_pos.ne']]
      exact mul_le_mul_of_nonneg_left hz_pow_ge (by positivity)
    exact hM_ge.trans (hpow_eq ▸ (mul_le_mul_of_nonneg_left hE_ge hc₀_pos.le).trans hu_ge1)

end Papers.arxiv_2607_12864
