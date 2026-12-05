module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keyi Wang, Robert Mieth, Ahmed Aziz Ezzat,
   "From Market Signals to Maintenance Decisions: Grid-Informed Maintenance Optimization in
   Offshore Wind Farms", arXiv:2610.28167 (v1), https://arxiv.org/abs/2610.28167v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.ConditionalDensity
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Stylized Grid-Informed Maintenance Model and Loss-Fraction Calculus

This module formalizes the stylized single-turbine maintenance model from Section 2.1
(`S:analytical_property`) and the deterministic loss-fraction analysis from Appendix A
(`app:proof_aware_blind`) of Wang, Mieth, and Ezzat (`arXiv:2610.28167v1`).

## Main declarations

* `Papers.arxiv_2610_28167.postCurtailedGen`, `Papers.arxiv_2610_28167.dailyRevenue`:
  post-curtailed daily generation $P_d = (1 - C_d) P^{\mathrm{nom}}$ and daily revenue
  $V_d = K_d (1 - C_d) P^{\mathrm{nom}}$.
* `Papers.arxiv_2610_28167.maintenanceLoss`,
  `Papers.arxiv_2610_28167.maintenanceLoss_eq_posPart`: maintenance-induced daily revenue loss
  $\Delta V_d = K_d [P_d - \min\{(1 - C_d) P^{\mathrm{nom}}, P^{\mathrm{nom}} - \Delta G\}]
  = K_d (\Delta G - C_d P^{\mathrm{nom}})^+$, plus full/partial absorption regimes.
* `Papers.arxiv_2610_28167.lossFraction`,
  `Papers.arxiv_2610_28167.maintenanceLoss_eq_dailyRevenue_mul_lossFraction`,
  `Papers.arxiv_2610_28167.hasDerivAt_lossFraction`,
  `Papers.arxiv_2610_28167.antitone_lossFraction`: curtailment loss fraction
  $q(c) = \frac{\Delta G / P^{\mathrm{nom}} - c}{1 - c}\mathbf{1}_{c < \Delta G/P^{\mathrm{nom}}}$
  for $c < 1$ and $q(1) = 0$, factorization $\Delta V = V q(C)$, derivative formula, and global
  antitonicity.
* `Papers.arxiv_2610_28167.minRevenueDay`, `Papers.arxiv_2610_28167.measurable_minRevenueDay`:
  canonical measurable first-index minimizer achieving `TauCeti.orderStatistic 0`.
* `Papers.arxiv_2610_28167.jointDensity`, `Papers.arxiv_2610_28167.condExpectedLoss`:
  bivariate joint density $f_C(c) f_{V \mid C}(v \mid c)$ and conditional expected maintenance loss
  $h(v) = v \int q(c)\, f_{C \mid V}(c \mid v)\,dc$ with nonnegativity and upper bounds.

## Source correspondence

* `IISE_Transactions_Latex_Template.tex` (`arXiv:2610.28167v1`):
  - `\label{eq:revenue_baseline}`: `postCurtailedGen`, `dailyRevenue`.
  - `\label{eq:analytical_loss}`: `maintenanceLoss`, `maintenanceLoss_eq_posPart`,
    `maintenanceLoss_eq_zero_of_le`, `maintenanceLoss_pos_of_lt`.
  - `\label{app:proof_aware_blind}`: `lossFraction`,
    `maintenanceLoss_eq_dailyRevenue_mul_lossFraction`, `hasDerivAt_lossFraction`,
    `antitone_lossFraction`, `minRevenueDay`, `condExpectedLoss`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the support-domain discrepancy in
Proposition 1 (`prop:aware_vs_blind`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti
open scoped Topology

namespace Papers.arxiv_2610_28167

/-! ### Baseline Generation, Revenue, and Maintenance-Induced Loss -/

section DeterministicModel

/-- Post-curtailed daily generation $P_d = (1 - C_d) P^{\mathrm{nom}}$ in the stylized
single-turbine model. -/
def postCurtailedGen (pNom c : ℝ) : ℝ :=
  (1 - c) * pNom

/-- Definitional unfolding of `postCurtailedGen`. -/
lemma postCurtailedGen_def (pNom c : ℝ) : postCurtailedGen pNom c = (1 - c) * pNom := by rfl

/-- Post-curtailed generation is nonnegative when $P^{\mathrm{nom}} \ge 0$ and $c \le 1$. -/
lemma postCurtailedGen_nonneg {pNom c : ℝ} (hp : 0 ≤ pNom) (hc : c ≤ 1) :
    0 ≤ postCurtailedGen pNom c := by
  rw [postCurtailedGen_def]
  exact mul_nonneg (sub_nonneg.2 hc) hp

/-- Daily wind power producer revenue $V_d = K_d (1 - C_d) P^{\mathrm{nom}}$ in the absence of
maintenance. -/
def dailyRevenue (pNom c k : ℝ) : ℝ :=
  k * postCurtailedGen pNom c

/-- Definitional unfolding of `dailyRevenue`. -/
lemma dailyRevenue_def (pNom c k : ℝ) : dailyRevenue pNom c k = k * ((1 - c) * pNom) := by rfl

/-- Daily revenue is nonnegative when $P^{\mathrm{nom}} \ge 0$, $c \le 1$, and $k \ge 0$. -/
lemma dailyRevenue_nonneg {pNom c k : ℝ} (hp : 0 ≤ pNom) (hc : c ≤ 1) (hk : 0 ≤ k) :
    0 ≤ dailyRevenue pNom c k := by
  rw [dailyRevenue_def]
  exact mul_nonneg hk (mul_nonneg (sub_nonneg.2 hc) hp)

/-- Maintenance-induced daily revenue loss
$\Delta V_d = K_d [P_d - \min\{(1 - C_d) P^{\mathrm{nom}}, P^{\mathrm{nom}} - \Delta G\}]$. -/
def maintenanceLoss (pNom deltaG c k : ℝ) : ℝ :=
  k * (postCurtailedGen pNom c - min (postCurtailedGen pNom c) (pNom - deltaG))

/-- Definitional unfolding of `maintenanceLoss`. -/
lemma maintenanceLoss_def (pNom deltaG c k : ℝ) :
    maintenanceLoss pNom deltaG c k =
      k * ((1 - c) * pNom - min ((1 - c) * pNom) (pNom - deltaG)) := by rfl

/-- Algebraic simplification of the maintenance-induced revenue loss:
$\Delta V_d = K_d (\Delta G - C_d P^{\mathrm{nom}})^+$. -/
theorem maintenanceLoss_eq_posPart (pNom deltaG c k : ℝ) :
    maintenanceLoss pNom deltaG c k = k * max (deltaG - c * pNom) 0 := by
  rw [maintenanceLoss_def]
  congr 1
  rcases le_total ((1 - c) * pNom) (pNom - deltaG) with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

/-- Maintenance-induced revenue loss is nonnegative for nonnegative electricity prices. -/
lemma maintenanceLoss_nonneg {pNom deltaG c k : ℝ} (hk : 0 ≤ k) :
    0 ≤ maintenanceLoss pNom deltaG c k := by
  rw [maintenanceLoss_eq_posPart]
  exact mul_nonneg hk (le_max_right _ _)

/-- Full curtailment absorption: whenever $C_d P^{\mathrm{nom}} \ge \Delta G$, existing curtailment
fully absorbs the maintenance-induced generation reduction and $\Delta V_d = 0$. -/
theorem maintenanceLoss_eq_zero_of_le {pNom deltaG c k : ℝ} (h : deltaG ≤ c * pNom) :
    maintenanceLoss pNom deltaG c k = 0 := by
  rw [maintenanceLoss_eq_posPart, max_eq_right (by linarith), mul_zero]

/-- Partial curtailment absorption: when $C_d P^{\mathrm{nom}} < \Delta G$, the maintenance-induced
revenue loss equals $K_d (\Delta G - C_d P^{\mathrm{nom}})$. -/
theorem maintenanceLoss_eq_mul_sub_of_lt {pNom deltaG c k : ℝ} (h : c * pNom < deltaG) :
    maintenanceLoss pNom deltaG c k = k * (deltaG - c * pNom) := by
  rw [maintenanceLoss_eq_posPart, max_eq_left (by linarith)]

/-- Under positive price and partial curtailment absorption ($C_d P^{\mathrm{nom}} < \Delta G$),
maintenance induces a strictly positive revenue loss. -/
theorem maintenanceLoss_pos_of_lt {pNom deltaG c k : ℝ} (hk : 0 < k) (h : c * pNom < deltaG) :
    0 < maintenanceLoss pNom deltaG c k := by
  rw [maintenanceLoss_eq_mul_sub_of_lt h]
  exact mul_pos hk (sub_pos.2 h)

end DeterministicModel

/-! ### Curtailment Loss Fraction $q(c)$ -/

section LossFraction

/-- Curtailment loss fraction
$q(c) = \frac{\Delta G / P^{\mathrm{nom}} - c}{1 - c} \mathbf{1}\{c < \Delta G / P^{\mathrm{nom}}\}$
for $c < 1$, and $q(c) = 0$ otherwise (in particular $q(1) = 0$). -/
noncomputable def lossFraction (pNom deltaG c : ℝ) : ℝ :=
  if c < deltaG / pNom ∧ c < 1 then (deltaG / pNom - c) / (1 - c) else 0

/-- Definitional unfolding of `lossFraction`. -/
lemma lossFraction_def (pNom deltaG c : ℝ) :
    lossFraction pNom deltaG c =
      if c < deltaG / pNom ∧ c < 1 then (deltaG / pNom - c) / (1 - c) else 0 := by rfl

/-- At full curtailment $c = 1$, $q(1) = 0$. -/
@[simp]
lemma lossFraction_one (pNom deltaG : ℝ) : lossFraction pNom deltaG 1 = 0 := by
  rw [lossFraction_def]
  simp

/-- When $c \ge \Delta G / P^{\mathrm{nom}}$, $q(c) = 0$. -/
lemma lossFraction_eq_zero_of_le {pNom deltaG c : ℝ} (hc : deltaG / pNom ≤ c) :
    lossFraction pNom deltaG c = 0 := by
  rw [lossFraction_def, ite_eq_right]
  intro h
  exact (not_lt.2 hc h.1).elim

/-- Formula for `lossFraction` in the active region $c < \Delta G / P^{\mathrm{nom}} \le 1$. -/
lemma lossFraction_of_lt {pNom deltaG c : ℝ} (hp : 0 < pNom) (hG : deltaG ≤ pNom)
    (hc : c < deltaG / pNom) :
    lossFraction pNom deltaG c = (deltaG / pNom - c) / (1 - c) := by
  have hγ : deltaG / pNom ≤ 1 := (div_le_one hp).2 hG
  rw [lossFraction_def, ite_eq_left ⟨hc, lt_of_lt_of_le hc hγ⟩]

/-- The loss fraction $q(c)$ is everywhere nonnegative. -/
lemma lossFraction_nonneg (pNom deltaG c : ℝ) : 0 ≤ lossFraction pNom deltaG c := by
  rw [lossFraction_def]
  split_ifs with h
  · exact div_nonneg (sub_nonneg.2 h.1.le) (sub_nonneg.2 h.2.le)
  · exact le_rfl

/-- Under $P^{\mathrm{nom}} > 0$ and $\Delta G \le P^{\mathrm{nom}}$, the loss fraction satisfies
$q(c) \le 1$ for all $c \in \mathbb{R}$. -/
lemma lossFraction_le_one {pNom deltaG : ℝ} (hp : 0 < pNom) (hG : deltaG ≤ pNom) (c : ℝ) :
    lossFraction pNom deltaG c ≤ 1 := by
  have hγ : deltaG / pNom ≤ 1 := (div_le_one hp).2 hG
  rw [lossFraction_def]
  split_ifs with h
  · exact (div_le_one (sub_pos.2 h.2)).2 (by linarith)
  · norm_num

/-- Multiplicative factorization $\Delta V = V \cdot q(C)$ for $P^{\mathrm{nom}} > 0$ and
$\Delta G \le P^{\mathrm{nom}}$. -/
theorem maintenanceLoss_eq_dailyRevenue_mul_lossFraction {pNom deltaG : ℝ}
    (hp : 0 < pNom) (hG : deltaG ≤ pNom) (c k : ℝ) :
    maintenanceLoss pNom deltaG c k = dailyRevenue pNom c k * lossFraction pNom deltaG c := by
  rw [maintenanceLoss_eq_posPart, dailyRevenue_def]
  by_cases hc : c < deltaG / pNom
  · have hγ : deltaG / pNom ≤ 1 := (div_le_one hp).2 hG
    have hc1 : 1 - c ≠ 0 := sub_ne_zero.2 (ne_of_gt (lt_of_lt_of_le hc hγ))
    have hcp : c * pNom < deltaG := (lt_div_iff₀ hp).1 hc
    rw [lossFraction_of_lt hp hG hc, max_eq_left (by linarith)]
    field_simp [hc1, hp.ne']
  · push Not at hc
    have hcp : deltaG ≤ c * pNom := (div_le_iff₀ hp).1 hc
    rw [lossFraction_eq_zero_of_le hc, max_eq_right (by linarith), mul_zero, mul_zero]

/-- Derivative of $q(c)$ on the active region $c < \Delta G / P^{\mathrm{nom}}$:
$q'(c) = (\Delta G / P^{\mathrm{nom}} - 1) / (1 - c)^2 \le 0$. -/
theorem hasDerivAt_lossFraction {pNom deltaG c : ℝ} (hp : 0 < pNom) (hG : deltaG ≤ pNom)
    (hc : c < deltaG / pNom) :
    HasDerivAt (lossFraction pNom deltaG) ((deltaG / pNom - 1) / (1 - c) ^ 2) c := by
  have hγ : deltaG / pNom ≤ 1 := (div_le_one hp).2 hG
  have hc1 : 1 - c ≠ 0 := sub_ne_zero.2 (ne_of_gt (lt_of_lt_of_le hc hγ))
  have hbase : HasDerivAt (fun x : ℝ ↦ (deltaG / pNom - x) / (1 - x))
      ((deltaG / pNom - 1) / (1 - c) ^ 2) c := by
    have h1 : HasDerivAt (fun x : ℝ ↦ deltaG / pNom - x) (-1) c := by
      simpa using (hasDerivAt_id c).const_sub (deltaG / pNom)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) c := by
      simpa using (hasDerivAt_id c).const_sub (1 : ℝ)
    convert h1.div h2 hc1 using 1
    ring
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hc] with x hx
  exact lossFraction_of_lt hp hG hx

/-- The curtailment loss fraction $q(c)$ is globally nonincreasing on $\mathbb{R}$ (and in
particular on $[0, 1]$) whenever $P^{\mathrm{nom}} > 0$ and $\Delta G \le P^{\mathrm{nom}}$. -/
theorem antitone_lossFraction {pNom deltaG : ℝ} (hp : 0 < pNom) (hG : deltaG ≤ pNom) :
    Antitone (lossFraction pNom deltaG) := by
  have hγ : deltaG / pNom ≤ 1 := (div_le_one hp).2 hG
  intro c₁ c₂ hle
  by_cases h2 : c₂ < deltaG / pNom
  · have h1 : c₁ < deltaG / pNom := lt_of_le_of_lt hle h2
    have h1' : 0 < 1 - c₁ := sub_pos.2 (lt_of_lt_of_le h1 hγ)
    have h2' : 0 < 1 - c₂ := sub_pos.2 (lt_of_lt_of_le h2 hγ)
    rw [lossFraction_of_lt hp hG h1, lossFraction_of_lt hp hG h2, div_le_div_iff₀ h2' h1']
    nlinarith
  · push Not at h2
    rw [lossFraction_eq_zero_of_le h2]
    exact lossFraction_nonneg pNom deltaG c₁

/-- Borel measurability of the curtailment loss fraction $q$. -/
theorem measurable_lossFraction (pNom deltaG : ℝ) : Measurable (lossFraction pNom deltaG) := by
  have heq : lossFraction pNom deltaG =
      fun c ↦ if c < deltaG / pNom ∧ c < 1 then (deltaG / pNom - c) / (1 - c) else 0 :=
    funext (lossFraction_def pNom deltaG)
  rw [heq]
  have hs : MeasurableSet {c : ℝ | c < deltaG / pNom ∧ c < 1} :=
    (measurableSet_Iio (a := deltaG / pNom)).inter (measurableSet_Iio (a := (1 : ℝ)))
  exact Measurable.ite hs
    ((measurable_const.sub measurable_id).div (measurable_const.sub measurable_id))
    measurable_const

end LossFraction

/-! ### Grid-Informed Minimum-Revenue Day Selector -/

section MinRevenueDay

/-- Canonical first-index minimizer of a nonempty finite revenue vector $v : \mathrm{Fin}\, N \to
\mathbb{R}$, breaking ties by choosing the earliest day attaining the minimum revenue
`TauCeti.orderStatistic 0 v`. -/
noncomputable def minRevenueDay {N : ℕ} [NeZero N] (v : Fin N → ℝ) : Fin N := by
  classical
  have hne : (Finset.univ.filter fun d : Fin N ↦ v d = orderStatistic 0 v).Nonempty := by
    rw [orderStatistic_zero]
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, hd.symm⟩⟩
  exact (Finset.univ.filter fun d : Fin N ↦ v d = orderStatistic 0 v).min' hne

/-- The revenue on `minRevenueDay v` equals the minimum order statistic $V_{(1)}$. -/
theorem apply_minRevenueDay_eq_orderStatistic {N : ℕ} [NeZero N] (v : Fin N → ℝ) :
    v (minRevenueDay v) = orderStatistic 0 v := by
  classical
  unfold minRevenueDay
  exact (Finset.mem_filter.1
    (Finset.min'_mem (Finset.univ.filter fun d : Fin N ↦ v d = orderStatistic 0 v) _)).2

/-- `minRevenueDay v` is the smallest index attaining the minimum revenue. -/
theorem minRevenueDay_eq_iff {N : ℕ} [NeZero N] (v : Fin N → ℝ) (i : Fin N) :
    minRevenueDay v = i ↔
      v i = orderStatistic 0 v ∧ ∀ j : Fin N, j < i → orderStatistic 0 v < v j := by
  classical
  unfold minRevenueDay
  set s : Finset (Fin N) := Finset.univ.filter fun d : Fin N ↦ v d = orderStatistic 0 v
  have hs_ne : s.Nonempty := by
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
    exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, by rw [orderStatistic_zero, hd]⟩⟩
  constructor
  · rintro rfl
    refine ⟨(Finset.mem_filter.1 (Finset.min'_mem s hs_ne)).2, fun j hj ↦ ?_⟩
    have hle : orderStatistic 0 v ≤ v j := by
      rw [orderStatistic_zero]
      exact Finset.inf'_le v (Finset.mem_univ j)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hj_mem : j ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ j, heq.symm⟩
    exact not_le_of_gt hj (Finset.min'_le s j hj_mem)
  · rintro ⟨hi, hlt⟩
    have hi_mem : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
    refine le_antisymm (Finset.min'_le s i hi_mem) ?_
    by_contra hnot
    have hlt_min : s.min' hs_ne < i := lt_of_not_ge hnot
    have heq := (Finset.mem_filter.1 (Finset.min'_mem s hs_ne)).2
    exact (hlt _ hlt_min).ne' heq

/-- Borel measurability of the canonical grid-informed day selector `minRevenueDay`. -/
theorem measurable_minRevenueDay {N : ℕ} [NeZero N] :
    Measurable (minRevenueDay (N := N)) := by
  intro S _
  have hS : minRevenueDay (N := N) ⁻¹' S = ⋃ i ∈ S, minRevenueDay (N := N) ⁻¹' {i} := by
    ext v
    simp
  rw [hS]
  refine MeasurableSet.biUnion (to_countable S) fun i _ ↦ ?_
  have hpre : minRevenueDay (N := N) ⁻¹' {i} =
      {v : Fin N → ℝ | v i = orderStatistic 0 v} ∩
        ⋂ j : Fin N, ⋂ (_ : j < i), {v : Fin N → ℝ | orderStatistic 0 v < v j} := by
    ext v
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact minRevenueDay_eq_iff v i
  rw [hpre]
  refine (measurableSet_eq_fun (measurable_pi_apply i) (measurable_orderStatistic 0)).inter ?_
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_orderStatistic 0) (measurable_pi_apply j)

end MinRevenueDay

/-! ### Joint Density and Conditional Expected Maintenance Loss $h(v)$ -/

section CondExpectedLoss

/-- Joint bivariate density of $(C, V)$ factored as $g(c, v) = f_C(c) f_{V \mid C}(v \mid c)$. -/
def jointDensity (fC : ℝ → ℝ) (fVC : ℝ → ℝ → ℝ) (c v : ℝ) : ℝ :=
  fC c * fVC v c

/-- Definitional unfolding of `jointDensity`. -/
lemma jointDensity_def (fC : ℝ → ℝ) (fVC : ℝ → ℝ → ℝ) (c v : ℝ) :
    jointDensity fC fVC c v = fC c * fVC v c := by rfl

/-- If $f_C(c) > 0$ and $f_{V \mid C}(\cdot \mid c)$ is an integrable density with unit integral,
then `ProbabilityTheory.condPDF (jointDensity fC fVC) c v` recovers $f_{V \mid C}(v \mid c)$. -/
theorem condPDF_jointDensity_eq {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ} {c : ℝ}
    (hfC_pos : 0 < fC c) (hint : Integrable (fun v ↦ fVC v c) volume)
    (hunit : ∫ v, fVC v c = 1) (v : ℝ) :
    condPDF (jointDensity fC fVC) c v = fVC v c := by
  have hint_g : Integrable (jointDensity fC fVC c) volume :=
    hint.const_mul (fC c)
  have hInt : ∫ t, jointDensity fC fVC c t = fC c := by
    change ∫ t, fC c * fVC t c = fC c
    rw [integral_const_mul, hunit, mul_one]
  rw [condPDF_of_integrable_of_integral_ne_zero hint_g (by rw [hInt]; exact hfC_pos.ne'), hInt,
    jointDensity_def, mul_div_cancel_left₀ _ hfC_pos.ne']

/-- Conditional expected maintenance-induced revenue loss given revenue $V = v$:
$h(v) = v \int_{\mathbb{R}} q(c)\, f_{C \mid V}(c \mid v)\,dc$, where $f_{C \mid V}(c \mid v)$ is
`ProbabilityTheory.condPDF (fun v c ↦ g c v) v c`. -/
noncomputable def condExpectedLoss (pNom deltaG : ℝ) (g : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  v * ∫ c, lossFraction pNom deltaG c * condPDF (fun v' c' ↦ g c' v') v c

/-- Definitional unfolding of `condExpectedLoss`. -/
lemma condExpectedLoss_def (pNom deltaG : ℝ) (g : ℝ → ℝ → ℝ) (v : ℝ) :
    condExpectedLoss pNom deltaG g v =
      v * ∫ c, lossFraction pNom deltaG c * condPDF (fun v' c' ↦ g c' v') v c := by rfl

/-- `condExpectedLoss` is nonnegative for $v \ge 0$ and nonnegative joint density $g$. -/
theorem condExpectedLoss_nonneg {pNom deltaG : ℝ} {g : ℝ → ℝ → ℝ}
    (hg_nn : ∀ c v, 0 ≤ g c v) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ condExpectedLoss pNom deltaG g v := by
  rw [condExpectedLoss_def]
  refine mul_nonneg hv (integral_nonneg fun c ↦ ?_)
  exact mul_nonneg (lossFraction_nonneg pNom deltaG c)
    (condPDF_nonneg (fun t ↦ hg_nn t v) c)

/-- Under $P^{\mathrm{nom}} > 0$, $\Delta G \le P^{\mathrm{nom}}$, and nonnegative joint density
$g$, `condExpectedLoss pNom deltaG g v ≤ v` whenever $v \ge 0$ and $c \mapsto g(c, v)$ is
integrable with positive integral. -/
theorem condExpectedLoss_le_self {pNom deltaG : ℝ} {g : ℝ → ℝ → ℝ}
    (hp : 0 < pNom) (hG : deltaG ≤ pNom) (hg_nn : ∀ c v, 0 ≤ g c v) {v : ℝ} (hv : 0 ≤ v)
    (hint : Integrable (fun c ↦ g c v) volume) (hpos : 0 < ∫ c, g c v) :
    condExpectedLoss pNom deltaG g v ≤ v := by
  rw [condExpectedLoss_def]
  have hpdf_int : Integrable (condPDF (fun v' c' ↦ g c' v') v) volume :=
    integrable_condPDF hint
  have hpdf_nn : ∀ c, 0 ≤ condPDF (fun v' c' ↦ g c' v') v c :=
    condPDF_nonneg (fun t ↦ hg_nn t v)
  have hprod_int :
      Integrable (fun c ↦ lossFraction pNom deltaG c * condPDF (fun v' c' ↦ g c' v') v c)
        volume := by
    refine hpdf_int.mono'
      ((measurable_lossFraction pNom deltaG).aestronglyMeasurable.mul
        hpdf_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun c ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (lossFraction_nonneg pNom deltaG c) (hpdf_nn c))]
    calc lossFraction pNom deltaG c * condPDF (fun v' c' ↦ g c' v') v c
        ≤ 1 * condPDF (fun v' c' ↦ g c' v') v c :=
          mul_le_mul_of_nonneg_right (lossFraction_le_one hp hG c) (hpdf_nn c)
      _ = condPDF (fun v' c' ↦ g c' v') v c := one_mul _
  have hle : ∫ c, lossFraction pNom deltaG c * condPDF (fun v' c' ↦ g c' v') v c ≤ 1 := by
    calc ∫ c, lossFraction pNom deltaG c * condPDF (fun v' c' ↦ g c' v') v c
        ≤ ∫ c, condPDF (fun v' c' ↦ g c' v') v c :=
          integral_mono hprod_int hpdf_int fun c ↦ by
            simpa using mul_le_mul_of_nonneg_right (lossFraction_le_one hp hG c) (hpdf_nn c)
      _ = 1 := integral_condPDF_eq_one hint hpos
  calc v * ∫ c, lossFraction pNom deltaG c * condPDF (fun v' c' ↦ g c' v') v c
      ≤ v * 1 := mul_le_mul_of_nonneg_left hle hv
    _ = v := mul_one v

end CondExpectedLoss

end Papers.arxiv_2610_28167
