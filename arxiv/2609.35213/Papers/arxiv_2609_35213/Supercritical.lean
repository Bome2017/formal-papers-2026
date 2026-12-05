module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Papers.arxiv_2609_35213.Defs
public import Papers.arxiv_2609_35213.LoopDeletion
public import Papers.arxiv_2609_35213.TreeGeneratingFunctions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2609_35213.CoveringAndSpectral
import Papers.arxiv_2609_35213.TreeReturns

/-!
# Supercritical Range Concentration with Only Diverging Girth

This module formalizes the supercritical range concentration theorem
(`\label{thm:supercritical}`, Section 2 and Section 8 of
`R-bridges.tex`, `arXiv:2609.35213`) under standard Lean axioms,
together with joint non-vacuity checks across the graph and parameter regimes.

## Main declarations

- **Vertex cardinality from diverging girth**:
  `tendsto_card_atTop_of_tendsto_girth`.
- **Supercritical return ratios and intermediate-return bound**:
  `tendsto_mul_card_mul_rho_pow_zero`, `tendsto_returnProb_div_stationaryWeight_supercritical`,
  `supercritical_return_ratios` (`\label{eq:superratios}`), `supercritical_middle_sum_le`
  (`\label{eq:supermiddle}`).
- **Moment limits and Theorem `thm:supercritical`**:
  `tendsto_bridgeExpect_approxRange_supercritical`,
  `tendsto_bridgeExpect_approxRange_sq_supercritical`,
  `tendsto_bridgeExpect_bridgeNormalizedRange_supercritical`,
  `tendsto_bridgeExpect_bridgeNormalizedRange_sq_supercritical`, `theorem_supercritical`.
- **Joint non-vacuity check**:
  `nonvacuity_checks`.

## Source correspondence

Corresponds to Section 2 (`\label{thm:supercritical}`, lines 283--289) and Section 8
(`Supercritical concentration with only diverging girth`, lines 978--1015, including
`\label{eq:superratios}` and `\label{eq:supermiddle}`) of
`R-bridges.tex` (`arXiv:2609.35213`).

-/

public section

open Filter Finset SimpleGraph
open scoped Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Diverging Vertex Cardinality from Diverging Girth -/

section GirthToCard

private lemma not_isAcyclic_of_one_le_girth {V : Type*} {G : SimpleGraph V} (hg : 1 ≤ G.girth) :
    ¬ G.IsAcyclic :=
  mt SimpleGraph.girth_eq_zero.mpr (by omega)

/-- On a family of finite $D$-regular graphs ($3 \le D$) whose girths diverge to $\infty$, the
vertex cardinalities $|V_i|$ automatically diverge to $\infty$ via the injective tree-ball bound
$(D - 1)^{\lfloor (g_i - 2) / 2 \rfloor} \le |V_i|$. -/
theorem tendsto_card_atTop_of_tendsto_girth {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {V : ι → Type*} [∀ i, Fintype (V i)] {G : ∀ i, SimpleGraph (V i)}
    [∀ i, DecidableRel (G i).Adj] (hreg : ∀ i, (G i).IsRegularOfDegree D)
    (hgirth : Tendsto (fun i ↦ (G i).girth) l atTop) :
    Tendsto (fun i ↦ Fintype.card (V i)) l atTop := by
  rw [tendsto_atTop]; intro M
  filter_upwards [hgirth.eventually_ge_atTop (2 * M + 2)] with i hi
  have hR : M ≤ treeBallRadius (G i) := by rw [treeBallRadius_def]; omega
  have hpow : M ≤ (D - 1) ^ treeBallRadius (G i) :=
    Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (by omega) M).trans (Nat.pow_le_pow_right (by omega) hR))
  exact hpow.trans
    (pow_treeBallRadius_le_card (hreg i) hD (not_isAcyclic_of_one_le_girth (by omega)))

end GirthToCard

/-! ### 2. Supercritical Decay, Return Ratios, and Intermediate-Return Bound -/

section SupercriticalEstimates

private lemma tendsto_log_mul_rpow_neg_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ Real.log x * x ^ (-δ)) atTop (𝓝 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Real.tendsto_log_atTop.const_mul_atTop hδ)).div_const δ
  rw [zero_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  rw [pow_one, Real.exp_neg, ← Real.exp_neg,
    show -(δ * Real.log x) = Real.log x * (-δ) by ring, ← Real.rpow_def_of_pos hx]
  field_simp [hδ.ne']

private lemma tendsto_nat_atTop_of_ratio_pos {ι : Type*} {l : Filter ι} {C : ℝ} (hC : 0 < C)
    {N : ι → ℕ} (hcard : Tendsto N l atTop) {m : ι → ℕ}
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (N i : ℝ)) l (𝓝 C)) :
    Tendsto m l atTop := by
  have hL_atTop : Tendsto (fun i ↦ Real.log (N i : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hm_real : Tendsto (fun i ↦ (m i : ℝ)) l atTop := by
    refine (hm_ratio.pos_mul_atTop hC hL_atTop).congr' ?_
    filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
    exact div_mul_cancel₀ _ hLi.ne'
  rw [tendsto_atTop]; intro K
  filter_upwards [hm_real.eventually_ge_atTop (K : ℝ)] with i hi
  exact Nat.cast_le.mp hi

/-- In the supercritical linear regime $m_i / \log N_i \to C > \gamma^{-1}$, we have
$m_i N_i \rho^{m_i} \to 0$. -/
theorem tendsto_mul_card_mul_rho_pow_zero {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {C : ℝ} (hC : (gamma D)⁻¹ < C) {N : ι → ℕ} (hcard : Tendsto N l atTop)
    {m : ι → ℕ} (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (N i : ℝ)) l (𝓝 C)) :
    Tendsto (fun i ↦ (m i : ℝ) * (N i : ℝ) * rho D ^ m i) l (𝓝 0) := by
  have hγ_pos : 0 < gamma D := gamma_pos hD
  have hγC_gt : 1 < gamma D * C := by
    calc (1 : ℝ) = gamma D * (gamma D)⁻¹ := (mul_inv_cancel₀ hγ_pos.ne').symm
      _ < gamma D * C := mul_lt_mul_of_pos_left hC hγ_pos
  let δ : ℝ := (gamma D * C - 1) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let C' : ℝ := (1 + δ) / gamma D
  have hC'_lt : C' < C := by dsimp [C', δ]; rw [div_lt_iff₀ hγ_pos]; linarith
  have hC_pos : 0 < C := (inv_pos.mpr hγ_pos).trans hC
  have hN_real : Tendsto (fun i ↦ (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hcard
  have hbound : Tendsto (fun i ↦ (2 * C) * (Real.log (N i : ℝ) * (N i : ℝ) ^ (-δ))) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_log_mul_rpow_neg_atTop hδ_pos).comp hN_real).const_mul (2 * C)
  refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (rho_pos hD).le _)) ?_ hbound
  filter_upwards [(tendsto_order.mp hm_ratio).1 C' hC'_lt,
    (tendsto_order.mp hm_ratio).2 (2 * C) (by linarith), hN_real.eventually_gt_atTop 1] with
      i hlo hhi hNi
  have hLi : 0 < Real.log (N i : ℝ) := Real.log_pos hNi
  have hNi_pos : 0 < (N i : ℝ) := zero_lt_one.trans hNi
  have hm_lo : C' * Real.log (N i : ℝ) ≤ (m i : ℝ) := ((lt_div_iff₀ hLi).mp hlo).le
  have hm_hi : (m i : ℝ) ≤ 2 * C * Real.log (N i : ℝ) := ((div_lt_iff₀ hLi).mp hhi).le
  have hexp_le : rho D ^ m i ≤ (N i : ℝ) ^ (-(1 + δ)) := by
    rw [← exp_neg_gamma_mul_natCast hD (m i), Real.rpow_def_of_pos hNi_pos]
    refine Real.exp_le_exp.mpr ?_
    have hγm : gamma D * C' = 1 + δ := by dsimp [C']; field_simp [hγ_pos.ne']
    nlinarith [hγ_pos, hm_lo, hγm]
  have hNrpow : (N i : ℝ) * (N i : ℝ) ^ (-(1 + δ)) = (N i : ℝ) ^ (-δ) := by
    rw [show -δ = (1 : ℝ) + -(1 + δ) by ring, Real.rpow_add hNi_pos, Real.rpow_one]
  have hmul_le := mul_le_mul (mul_le_mul_of_nonneg_right hm_hi hNi_pos.le) hexp_le
    (pow_nonneg (rho_pos hD).le _) (by positivity)
  calc (m i : ℝ) * (N i : ℝ) * rho D ^ m i
      ≤ (2 * C * Real.log (N i : ℝ) * (N i : ℝ)) * (N i : ℝ) ^ (-(1 + δ)) := hmul_le
    _ = 2 * C * (Real.log (N i : ℝ) * ((N i : ℝ) * (N i : ℝ) ^ (-(1 + δ)))) := by ring
    _ = 2 * C * (Real.log (N i : ℝ) * (N i : ℝ) ^ (-δ)) := by rw [hNrpow]

private lemma tendsto_card_mul_rho_pow_zero {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {C : ℝ} (hC : (gamma D)⁻¹ < C) {N : ι → ℕ} (hcard : Tendsto N l atTop)
    {m : ι → ℕ} (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (N i : ℝ)) l (𝓝 C)) :
    Tendsto (fun i ↦ (N i : ℝ) * rho D ^ m i) l (𝓝 0) := by
  have hm_top := tendsto_nat_atTop_of_ratio_pos ((inv_pos.mpr (gamma_pos hD)).trans hC) hcard
    hm_ratio
  refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (rho_pos hD).le _)) ?_
    (tendsto_mul_card_mul_rho_pow_zero hD hC hcard hm_ratio)
  filter_upwards [hm_top.eventually_ge_atTop 1] with i hmi
  have hm1 : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hmi
  have hnn : 0 ≤ (N i : ℝ) * rho D ^ m i :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (rho_pos hD).le _)
  nlinarith

private lemma tendsto_div_card_zero_of_ratio {ι : Type*} {l : Filter ι} {C : ℝ}
    {N : ι → ℕ} (hcard : Tendsto N l atTop) {m : ι → ℕ}
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (N i : ℝ)) l (𝓝 C)) :
    Tendsto (fun i ↦ (m i : ℝ) / (N i : ℝ)) l (𝓝 0) := by
  have hN_real : Tendsto (fun i ↦ (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hcard
  have hlog_div : Tendsto (fun i ↦ Real.log (N i : ℝ) / (N i : ℝ)) l (𝓝 0) := by
    refine ((tendsto_log_mul_rpow_neg_atTop zero_lt_one).comp hN_real).congr' ?_
    filter_upwards [hN_real.eventually_gt_atTop 0] with i hNi
    dsimp only [Function.comp_def]; rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hprod := hm_ratio.mul hlog_div
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp hN_real).eventually_gt_atTop 0] with i hLi
  dsimp only [Function.comp_def] at hLi
  exact div_mul_div_cancel₀ hLi.ne'

/-- First part of `\label{eq:superratios}`: in the supercritical regime $m_i / \log N_i \to C >
\gamma^{-1}$ along even bridge lengths, $u_N(m_i) / s_N \to 1$. -/
theorem tendsto_returnProb_div_stationaryWeight_supercritical {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C)) :
    Tendsto (fun i ↦ returnProb (G i) (o i) (m i) / stationaryWeight (G i)) l (𝓝 1) := by
  have hupper := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_card_mul_rho_pow_zero hD hC hcard hm_ratio)
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hcard.eventually_ge_atTop 1, hm_even] with i hN1 hev
    have : Nonempty (V i) := Fintype.card_pos_iff.mp hN1
    exact (one_le_div (stationaryWeight_pos (G i))).mpr
      (stationaryWeight_le_returnProb_of_even (hR i) (hvt i) hD (o i) hev)
  · filter_upwards [hcard.eventually_ge_atTop 1, hm_even] with i hN1 hev
    have : Nonempty (V i) := Fintype.card_pos_iff.mp hN1
    have hs_pos : 0 < stationaryWeight (G i) := stationaryWeight_pos (G i)
    have hdiff := returnProb_sub_stationaryWeight_le_of_even (hR i) (hvt i) hD (o i) hev
    have hdiv : returnProb (G i) (o i) (m i) / stationaryWeight (G i) ≤
        1 + rho D ^ m i / stationaryWeight (G i) := by
      rw [div_le_iff₀ hs_pos, add_mul, div_mul_cancel₀ _ hs_pos.ne', one_mul]; linarith
    have ha_le : rho D ^ m i / stationaryWeight (G i) ≤ (Fintype.card (V i) : ℝ) * rho D ^ m i := by
      rw [stationaryWeight_def, div_div_eq_mul_div, mul_comm (rho D ^ m i) _]
      exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (rho_pos hD).le _))
        (one_le_bipartiteFactor (G i))
    linarith

/-- Equation `\label{eq:superratios}` (`R-bridges.tex`, lines 987--989): in the supercritical regime
$m_i / \log N_i \to C > \gamma^{-1}$ along even bridge lengths, $u_N(m_i) / s_N \to 1$ and for
every fixed even $r \in \mathbb{N}$, $u_N(m_i - r) / u_N(m_i) \to 1$. -/
theorem supercritical_return_ratios {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C)) :
    Tendsto (fun i ↦ returnProb (G i) (o i) (m i) / stationaryWeight (G i)) l (𝓝 1) ∧
      ∀ r : ℕ, Even r →
        Tendsto (fun i ↦ returnProb (G i) (o i) (m i - r) / returnProb (G i) (o i) (m i))
          l (𝓝 1) := by
  have hm_lim := tendsto_returnProb_div_stationaryWeight_supercritical hD hC o hR hvt hcard hm_even
    hm_ratio
  refine ⟨hm_lim, fun r hr ↦ ?_⟩
  have hm_top := tendsto_nat_atTop_of_ratio_pos ((inv_pos.mpr (gamma_pos hD)).trans hC) hcard
    hm_ratio
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hm_sub_even : ∀ᶠ i in l, Even (m i - r) := by
    filter_upwards [hm_even, hm_top.eventually_ge_atTop r] with i ⟨a, _⟩ _
    obtain ⟨b, _⟩ := hr; exact ⟨a - b, by omega⟩
  have hm_sub_ratio :
      Tendsto (fun i ↦ ((m i - r : ℕ) : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C) := by
    have hdiff : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ) -
        (r : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C) := by
      simpa [div_eq_mul_inv] using
        hm_ratio.sub ((tendsto_const_nhds (x := (r : ℝ))).mul hL_atTop.inv_tendsto_atTop)
    refine hdiff.congr' ?_
    filter_upwards [hm_top.eventually_ge_atTop r, hL_atTop.eventually_gt_atTop 0] with i hge _
    rw [Nat.cast_sub hge, sub_div]
  have hquot := (tendsto_returnProb_div_stationaryWeight_supercritical hD hC o hR hvt hcard
    hm_sub_even hm_sub_ratio).div hm_lim one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hcard.eventually_ge_atTop 1] with i hN1
  have : Nonempty (V i) := Fintype.card_pos_iff.mp hN1
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (stationaryWeight_pos (G i)).ne' _ _

private lemma sum_Icc_rho_pow_le {D : ℕ} (hD : 3 ≤ D) (L M : ℕ) :
    ∑ r ∈ Finset.Icc L M, rho D ^ r ≤ (1 - rho D)⁻¹ * rho D ^ L := by
  have hρ_pos : 0 < rho D := rho_pos hD
  have hρ_lt : rho D < 1 := rho_lt_one hD
  have h1mρ_pos : 0 < 1 - rho D := sub_pos.mpr hρ_lt
  by_cases hLM : M < L
  · rw [Finset.Icc_eq_empty_of_lt hLM, Finset.sum_empty]; positivity
  · push Not at hLM
    calc ∑ r ∈ Finset.Icc L M, rho D ^ r
        = ∑ k ∈ Finset.range (M + 1 - L), rho D ^ (L + k) := by
          change ∑ r ∈ Finset.Ico L (M + 1), rho D ^ r = _; rw [Finset.sum_Ico_eq_sum_range]
      _ = rho D ^ L * ∑ k ∈ Finset.range (M + 1 - L), rho D ^ k := by
          simp_rw [pow_add, ← Finset.mul_sum]
      _ = rho D ^ L * ((1 - rho D ^ (M + 1 - L)) / (1 - rho D)) := by
          rw [geom_sum_eq hρ_lt.ne]; congr 1
          field_simp [show rho D - 1 ≠ 0 by linarith, h1mρ_pos.ne']; ring
      _ ≤ rho D ^ L * (1 / (1 - rho D)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h1mρ_pos.le)
            (pow_nonneg hρ_pos.le L)
          have : 0 ≤ rho D ^ (M + 1 - L) := pow_nonneg hρ_pos.le _
          linarith
      _ = (1 - rho D)⁻¹ * rho D ^ L := by rw [one_div, mul_comm]

/-- Equation `\label{eq:supermiddle}` (`R-bridges.tex`, lines 990--995): on any finite
vertex-transitive $D$-regular Ramanujan graph with $3 \le D$, even $m$, and $1 \le L$,
$$\sum_{r=L}^{m-L} \frac{u_N(r) u_N(m-r)}{u_N(m)} \le
\max\bigl(2, 2(1 - \rho)^{-1}\bigr)\left(\rho^L + \frac{m}{N} + m N \rho^m\right).$$ -/
theorem supercritical_middle_sum_le {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (hD : 3 ≤ D) (o : V) (hR : IsRamanujan G D) (hvt : G.IsVertexTransitive) {m L : ℕ}
    (hm_even : Even m) (hL1 : 1 ≤ L) :
    ∑ r ∈ Finset.Icc L (m - L),
        returnProb G o r * returnProb G o (m - r) / returnProb G o m ≤
      max 2 (2 * (1 - rho D)⁻¹) *
        (rho D ^ L + (m : ℝ) / (Fintype.card V : ℝ) +
          (m : ℝ) * (Fintype.card V : ℝ) * rho D ^ m) := by
  have : Nonempty V := hR.connected.nonempty
  have hs_pos : 0 < stationaryWeight G := stationaryWeight_pos G
  have hs_le : stationaryWeight G ≤ returnProb G o m :=
    stationaryWeight_le_returnProb_of_even hR hvt hD o hm_even
  have hum_pos : 0 < returnProb G o m := hs_pos.trans_le hs_le
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_pos : 0 < rho D := rho_pos hD
  have hcardR : ((Finset.Icc L (m - L)).card : ℝ) ≤ m := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc L (m - L)).card ≤ m)
  have hprod_le : ∀ r ∈ Finset.Icc L (m - L),
      returnProb G o r * returnProb G o (m - r) ≤
        stationaryWeight G ^ 2 + stationaryWeight G * rho D ^ (m - r) +
          stationaryWeight G * rho D ^ r + rho D ^ m := fun r hr ↦ by
    have hrm : r ≤ m := by rw [Finset.mem_Icc] at hr; omega
    have hmul := mul_le_mul (returnProb_le_stationaryWeight_add_pow hR hvt hD o r)
      (returnProb_le_stationaryWeight_add_pow hR hvt hD o (m - r))
      (returnProb_nonneg G o (m - r)) (add_nonneg hs_pos.le (pow_nonneg hρ_pos.le r))
    have hpow : rho D ^ r * rho D ^ (m - r) = rho D ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hrm]
    linarith
  have hrev_sum : ∑ r ∈ Finset.Icc L (m - L), rho D ^ (m - r) =
      ∑ r ∈ Finset.Icc L (m - L), rho D ^ r :=
    Finset.sum_bij (fun r _ ↦ m - r) (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun r hr ↦ ⟨m - r, by rw [Finset.mem_Icc] at hr ⊢; omega, by
        rw [Finset.mem_Icc] at hr; omega⟩)
      (fun _ _ ↦ rfl)
  have hsum_num :
      ∑ r ∈ Finset.Icc L (m - L), returnProb G o r * returnProb G o (m - r) ≤
        (m : ℝ) * stationaryWeight G ^ 2 +
          2 * (1 - rho D)⁻¹ * stationaryWeight G * rho D ^ L + (m : ℝ) * rho D ^ m := by
    have h1 := Finset.sum_le_sum hprod_le
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
    have hsum_s2 := mul_le_mul_of_nonneg_right hcardR (sq_nonneg (stationaryWeight G))
    have hsum_rm := mul_le_mul_of_nonneg_right hcardR (pow_nonneg hρ_pos.le m)
    have hsum_r := mul_le_mul_of_nonneg_left (sum_Icc_rho_pow_le hD L (m - L)) hs_pos.le
    rw [hrev_sum] at h1; linarith
  have h1mρ_nn : 0 ≤ 1 - rho D := (sub_pos.mpr (rho_lt_one hD)).le
  have hdiv :
      (∑ r ∈ Finset.Icc L (m - L), returnProb G o r * returnProb G o (m - r)) / returnProb G o m ≤
        ((m : ℝ) * stationaryWeight G ^ 2 + 2 * (1 - rho D)⁻¹ * stationaryWeight G * rho D ^ L +
          (m : ℝ) * rho D ^ m) / stationaryWeight G :=
    (div_le_div_of_nonneg_right hsum_num hum_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hs_pos hs_le)
  have hs_le_two : stationaryWeight G ≤ 2 / (Fintype.card V : ℝ) := by
    rw [stationaryWeight_def]; exact div_le_div_of_nonneg_right (bipartiteFactor_le_two G) hN_pos.le
  have hinv_s : (stationaryWeight G)⁻¹ ≤ (Fintype.card V : ℝ) := by
    rw [stationaryWeight_def, inv_div]
    exact div_le_self (Nat.cast_nonneg _) (one_le_bipartiteFactor G)
  have hterm1 : (m : ℝ) * stationaryWeight G ^ 2 / stationaryWeight G ≤
      2 * ((m : ℝ) / (Fintype.card V : ℝ)) := by
    calc (m : ℝ) * stationaryWeight G ^ 2 / stationaryWeight G
        = (m : ℝ) * stationaryWeight G := by field_simp [hs_pos.ne']
      _ ≤ (m : ℝ) * (2 / (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_le_two (Nat.cast_nonneg m)
      _ = 2 * ((m : ℝ) / (Fintype.card V : ℝ)) := by ring
  have hterm2 : 2 * (1 - rho D)⁻¹ * stationaryWeight G * rho D ^ L / stationaryWeight G =
      2 * (1 - rho D)⁻¹ * rho D ^ L := by field_simp [hs_pos.ne']
  have hterm3 : (m : ℝ) * rho D ^ m / stationaryWeight G ≤
      (m : ℝ) * (Fintype.card V : ℝ) * rho D ^ m := by
    rw [div_eq_mul_inv]
    calc (m : ℝ) * rho D ^ m * (stationaryWeight G)⁻¹
        ≤ (m : ℝ) * rho D ^ m * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_left hinv_s (by positivity)
      _ = (m : ℝ) * (Fintype.card V : ℝ) * rho D ^ m := by ring
  let C₁ : ℝ := max 2 (2 * (1 - rho D)⁻¹)
  have h1 := mul_le_mul_of_nonneg_right (le_max_left 2 (2 * (1 - rho D)⁻¹))
    (by positivity : 0 ≤ (m : ℝ) / (Fintype.card V : ℝ))
  have h2 := mul_le_mul_of_nonneg_right (le_max_right 2 (2 * (1 - rho D)⁻¹))
    (pow_nonneg hρ_pos.le L)
  have h3 := mul_le_mul_of_nonneg_right
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left 2 (2 * (1 - rho D)⁻¹)))
    (by positivity : 0 ≤ (m : ℝ) * (Fintype.card V : ℝ) * rho D ^ m)
  rw [← Finset.sum_div]
  calc (∑ r ∈ Finset.Icc L (m - L), returnProb G o r * returnProb G o (m - r)) / returnProb G o m
      ≤ ((m : ℝ) * stationaryWeight G ^ 2 + 2 * (1 - rho D)⁻¹ * stationaryWeight G * rho D ^ L +
          (m : ℝ) * rho D ^ m) / stationaryWeight G := hdiv
    _ = (m : ℝ) * stationaryWeight G ^ 2 / stationaryWeight G +
          2 * (1 - rho D)⁻¹ * stationaryWeight G * rho D ^ L / stationaryWeight G +
          (m : ℝ) * rho D ^ m / stationaryWeight G := by ring
    _ ≤ C₁ * (rho D ^ L + (m : ℝ) / (Fintype.card V : ℝ) +
          (m : ℝ) * (Fintype.card V : ℝ) * rho D ^ m) := by linarith

end SupercriticalEstimates

/-! ### 3. Moment Convergence and Theorem `thm:supercritical` -/

section SupercriticalTheorem

private lemma bridgeExpect_const {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] (c : ℝ) : bridgeExpect G o m (fun _ ↦ c) = c := by
  rw [bridgeExpect_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bridgeCount_def,
    walkCount_def]
  exact mul_div_cancel_left₀ c (Nat.cast_pos.mpr Fintype.card_pos).ne'

private lemma bridgeExpect_add {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f g : WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m (fun w ↦ f w + g w) = bridgeExpect G o m f + bridgeExpect G o m g := by
  rw [bridgeExpect_def, bridgeExpect_def, bridgeExpect_def, Finset.sum_add_distrib, add_div]

private lemma bridgeExpect_sub {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f g : WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m (fun w ↦ f w - g w) = bridgeExpect G o m f - bridgeExpect G o m g := by
  rw [bridgeExpect_def, bridgeExpect_def, bridgeExpect_def, Finset.sum_sub_distrib, sub_div]

private lemma bridgeExpect_const_mul {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (c : ℝ) (f : WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m (fun w ↦ c * f w) = c * bridgeExpect G o m f := by
  rw [bridgeExpect_def, bridgeExpect_def, ← Finset.mul_sum, mul_div_assoc]

private lemma bridgeExpect_div_const {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f : WalkOfLength G o o m → ℝ) (c : ℝ) :
    bridgeExpect G o m (fun w ↦ f w / c) = bridgeExpect G o m f / c := by
  simp only [div_eq_mul_inv, mul_comm _ c⁻¹]; exact bridgeExpect_const_mul G o m c⁻¹ f

private lemma bridgeExpect_sum {V : Type*} [Fintype V] {α : Type*} (G : SimpleGraph V) (o : V)
    (m : ℕ) (s : Finset α) (f : α → WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m (fun w ↦ ∑ a ∈ s, f a w) = ∑ a ∈ s, bridgeExpect G o m (f a) := by
  rw [bridgeExpect_def, Finset.sum_comm, Finset.sum_div]; rfl

private lemma abs_bridgeExpect_le {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f : WalkOfLength G o o m → ℝ) :
    |bridgeExpect G o m f| ≤ bridgeExpect G o m (fun w ↦ |f w|) := by
  rw [bridgeExpect_def, bridgeExpect_def, abs_div,
    abs_of_nonneg (a := (bridgeCount G o m : ℝ)) (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private lemma bridgeExpect_le_bridgeExpect {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (m : ℕ) {f g : WalkOfLength G o o m → ℝ} (hfg : ∀ w, f w ≤ g w) :
    bridgeExpect G o m f ≤ bridgeExpect G o m g := by
  rw [bridgeExpect_def, bridgeExpect_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hfg w) (Nat.cast_nonneg _)

private lemma bridgeExpect_nonneg_of_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (m : ℕ) {f : WalkOfLength G o o m → ℝ} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ bridgeExpect G o m f := by
  rw [bridgeExpect_def]; exact div_nonneg (Finset.sum_nonneg fun w _ ↦ hf w) (Nat.cast_nonneg _)

private lemma bridgeExpect_le_one_of_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (m : ℕ) [Nonempty (WalkOfLength G o o m)] {f : WalkOfLength G o o m → ℝ}
    (hf : ∀ w, f w ≤ 1) : bridgeExpect G o m f ≤ 1 :=
  (bridgeExpect_le_bridgeExpect G o m hf).trans_eq (bridgeExpect_const G o m 1)

private lemma sum_powerset_prod_treeFirstReturnProb_eq_truncatedBeta_pow (D L k : ℕ) :
    (∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card *
        ∑ r : A → Finset.Icc 1 L, ∏ j : A, treeFirstReturnProb D (r j).1) =
      truncatedBeta D L ^ k := by
  symm
  calc truncatedBeta D L ^ k
      = ∏ _j : Fin k, (1 - ∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r) := by
        rw [truncatedBeta_def, Finset.prod_const, Finset.card_fin]
    _ = ∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card *
          ∏ _j ∈ A, ∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r := by
        rw [Finset.prod_sub (fun _ ↦ (1 : ℝ))
          (fun _ ↦ ∑ r ∈ Finset.Icc 1 L, treeFirstReturnProb D r) Finset.univ,
          Finset.powerset_univ]
        exact Finset.sum_congr rfl fun A _ ↦ by simp only [Finset.prod_const_one, mul_one]
    _ = ∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card *
          ∑ r : A → Finset.Icc 1 L, ∏ j : A, treeFirstReturnProb D (r j).1 := by
        refine Finset.sum_congr rfl fun A _ ↦ congrArg _ ?_
        rw [← Finset.prod_coe_sort A]; simp_rw [← Finset.sum_coe_sort (Finset.Icc 1 L)]
        exact Fintype.prod_sum (fun (_ : A) (r : Finset.Icc 1 L) ↦ treeFirstReturnProb D r.1)

private lemma tendsto_loopDeletion_sum_eq_truncatedBeta_pow {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C))
    (L k : ℕ) :
    Tendsto (fun i ↦
        ∑ A : Finset (Fin k), (-1 : ℝ) ^ A.card *
          ∑ r : A → Finset.Icc 1 L,
            (∏ j : A, treeFirstReturnProb D (r j).1) *
              (returnProb (G i) (o i) (m i - ∑ j : A, (r j).1) / returnProb (G i) (o i) (m i)))
      l (𝓝 (truncatedBeta D L ^ k)) := by
  have hratios := (supercritical_return_ratios hD hC o hR hvt hcard hm_even hm_ratio).2
  rw [← sum_powerset_prod_treeFirstReturnProb_eq_truncatedBeta_pow D L k]
  refine tendsto_finsetSum Finset.univ fun A _ ↦
    (tendsto_finsetSum Finset.univ fun r _ ↦ ?_).const_mul _
  by_cases hev : ∀ j : A, Even (r j).1
  · simpa only [mul_one] using
      (hratios (∑ j : A, (r j).1) (Finset.even_sum _ fun j _ ↦ hev j)).const_mul _
  · push Not at hev
    obtain ⟨j₀, hj₀⟩ := hev
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀)
      (treeFirstReturnProb_odd hj₀)]
    simp only [zero_mul]; exact tendsto_const_nhds

private lemma overlappingWindows_card_le (m L : ℕ) (hm : 0 < m) :
    ((Finset.range m ×ˢ Finset.range m).filter
        fun p ↦ ¬ Disjoint (cyclicWindow m L p.1) (cyclicWindow m L p.2)).card ≤
      m * (L + 1) ^ 2 := by
  let S₀ := Finset.range m ×ˢ (Finset.range (L + 1) ×ˢ Finset.range (L + 1))
  let φ : ℕ × ℕ × ℕ → ℕ × ℕ := fun x ↦ (x.1, (x.1 + x.2.1 + (m - x.2.2 % m)) % m)
  have hsub : ((Finset.range m ×ˢ Finset.range m).filter
      fun p ↦ ¬ Disjoint (cyclicWindow m L p.1) (cyclicWindow m L p.2)) ⊆ S₀.image φ := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hnot⟩
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnot
    rw [mem_cyclicWindow_iff] at hx1 hx2
    obtain ⟨t₁, ht₁, rfl⟩ := hx1
    obtain ⟨t₂, ht₂, hmod2⟩ := hx2
    refine Finset.mem_image.mpr ⟨(p.1, t₁, t₂), ?_, ?_⟩
    · simp only [S₀, Finset.mem_product, Finset.mem_range]
      exact ⟨hp1, Nat.lt_succ_of_le ht₁, Nat.lt_succ_of_le ht₂⟩
    · ext
      · rfl
      · dsimp only [φ]
        have hstep : (t₂ + (m - t₂ % m)) % m = 0 := by
          rw [← Nat.mod_add_mod, Nat.add_sub_cancel' (Nat.mod_lt t₂ hm).le, Nat.mod_self]
        calc (p.1 + t₁ + (m - t₂ % m)) % m
            = ((p.1 + t₁) % m + (m - t₂ % m)) % m := (Nat.mod_add_mod _ m _).symm
          _ = ((p.2 + t₂) % m + (m - t₂ % m)) % m := by rw [hmod2]
          _ = (p.2 + (t₂ + (m - t₂ % m))) % m := by rw [Nat.mod_add_mod, Nat.add_assoc]
          _ = (p.2 % m + 0) % m := by rw [Nat.add_mod, hstep]
          _ = p.2 := by rw [add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hp2]
  have hS₀ : S₀.card = m * (L + 1) ^ 2 := by
    dsimp only [S₀]; rw [Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_range]; ring
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq hS₀)

private lemma supercritical_card_and_m_atTop {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (hR : ∀ i, IsRamanujan (G i) D)
    (hgirth : Tendsto (fun i ↦ (G i).girth) l atTop)
    {m : ι → ℕ}
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C)) :
    Tendsto (fun i ↦ Fintype.card (V i)) l atTop ∧ Tendsto m l atTop := by
  classical
  have hcard := tendsto_card_atTop_of_tendsto_girth hD (fun i ↦ (hR i).isRegularOfDegree) hgirth
  exact ⟨hcard, tendsto_nat_atTop_of_ratio_pos ((inv_pos.mpr (gamma_pos hD)).trans hC) hcard
    hm_ratio⟩

/-- First-moment limit of the approximating sum $Y_{m,L}$ in the supercritical regime: for each
fixed $L \in \mathbb{N}$, $\mathbb{E}^{\mathrm{br}}_{N,m}[Y_{m,L}] \to \beta_L$. -/
theorem tendsto_bridgeExpect_approxRange_supercritical {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : Tendsto (fun i ↦ (G i).girth) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C))
    (L : ℕ) :
    Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) (approxRange L)) l
      (𝓝 (truncatedBeta D L)) := by
  classical
  obtain ⟨hcard, hm_top⟩ := supercritical_card_and_m_atTop hD hC hR hgirth hm_ratio
  have hlim := tendsto_loopDeletion_sum_eq_truncatedBeta_pow hD hC o hR hvt hcard hm_even hm_ratio
    L 1
  rw [pow_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hm_even, hgirth.eventually_gt_atTop L,
    hm_top.eventually_gt_atTop (1 * (L + 1))] with i hev hLg hkm
  have hm_rpos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsingle : ∀ idx₀ : ℕ,
      bridgeExpect (G i) (o i) (m i) (fun w ↦ localNoReturnInd L w idx₀) =
        ∑ A : Finset (Fin 1), (-1 : ℝ) ^ A.card *
          ∑ r : A → Finset.Icc 1 L,
            (∏ j : A, treeFirstReturnProb D (r j).1) *
              (returnProb (G i) (o i) (m i - ∑ j : A, (r j).1) /
                returnProb (G i) (o i) (m i)) := fun idx₀ ↦ by
    simpa only [Finset.prod_const, Finset.card_fin, pow_one] using
      lemma_looperasure (hR i).isRegularOfDegree (by omega) (hvt i) (o i)
        ((hR i).not_isAcyclic hD) hev hLg hkm (fun _ : Fin 1 ↦ idx₀)
        (fun j₁ j₂ hne ↦ False.elim (hne (Subsingleton.elim j₁ j₂)))
  have happrox_eq : (approxRange L : WalkOfLength (G i) (o i) (o i) (m i) → ℝ) =
      fun w ↦ (∑ idx₀ ∈ Finset.range (m i), localNoReturnInd L w idx₀) / (m i : ℝ) := by
    ext w; exact approxRange_def L w
  symm
  rw [happrox_eq, bridgeExpect_div_const, bridgeExpect_sum]
  simp_rw [hsingle, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hm_rpos.ne'

/-- Second-moment limit of the approximating sum $Y_{m,L}$ in the supercritical regime: for each
fixed $L \in \mathbb{N}$, $\mathbb{E}^{\mathrm{br}}_{N,m}[Y_{m,L}^2] \to \beta_L^2$. -/
theorem tendsto_bridgeExpect_approxRange_sq_supercritical {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : Tendsto (fun i ↦ (G i).girth) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C))
    (L : ℕ) :
    Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) (fun w ↦ approxRange L w ^ 2)) l
      (𝓝 (truncatedBeta D L ^ 2)) := by
  classical
  obtain ⟨hcard, hm_top⟩ := supercritical_card_and_m_atTop hD hC hR hgirth hm_ratio
  have hm_real_top : Tendsto (fun i ↦ (m i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  let S : ι → Finset (ℕ × ℕ) := fun i ↦ Finset.range (m i) ×ˢ Finset.range (m i)
  let Sdisj : ι → Finset (ℕ × ℕ) := fun i ↦
    (S i).filter fun p ↦ Disjoint (cyclicWindow (m i) L p.1) (cyclicWindow (m i) L p.2)
  let Sov : ι → Finset (ℕ × ℕ) := fun i ↦
    (S i).filter fun p ↦ ¬ Disjoint (cyclicWindow (m i) L p.1) (cyclicWindow (m i) L p.2)
  let f2 : ∀ i, ℕ × ℕ → ℝ := fun i p ↦
    bridgeExpect (G i) (o i) (m i) (fun w ↦ localNoReturnInd L w p.1 * localNoReturnInd L w p.2)
  let F2 : ι → ℝ := fun i ↦
    ∑ A : Finset (Fin 2), (-1 : ℝ) ^ A.card *
      ∑ r : A → Finset.Icc 1 L,
        (∏ j : A, treeFirstReturnProb D (r j).1) *
          (returnProb (G i) (o i) (m i - ∑ j : A, (r j).1) / returnProb (G i) (o i) (m i))
  have hSov_ratio : Tendsto (fun i ↦ (Sov i).card / (m i : ℝ) ^ 2) l (𝓝 0) := by
    have hbd : Tendsto (fun i ↦ ((L + 1 : ℝ) ^ 2) / (m i : ℝ)) l (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := ((L + 1 : ℝ) ^ 2))).mul hm_real_top.inv_tendsto_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ by positivity) ?_ hbd
    filter_upwards [hm_top.eventually_gt_atTop 0] with i hmi
    have hm_rpos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr hmi
    have hcard_le : ((Sov i).card : ℝ) ≤ (m i : ℝ) * (L + 1 : ℝ) ^ 2 := by
      exact_mod_cast overlappingWindows_card_le (m i) L hmi
    exact (div_le_div_of_nonneg_right hcard_le (sq_nonneg _)).trans_eq
      (by rw [sq (m i : ℝ), mul_div_mul_left _ _ hm_rpos.ne'])
  have hSdisj_ratio : Tendsto (fun i ↦ ((Sdisj i).card : ℝ) / (m i : ℝ) ^ 2) l (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hSov_ratio
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hm_top.eventually_gt_atTop 0] with i hmi
    have hsum_card : (Sdisj i).card + (Sov i).card = m i ^ 2 := by
      simpa [Sdisj, Sov, S, Finset.card_product, Finset.card_range, sq] using
        Finset.card_filter_add_card_filter_not (s := S i)
          (p := fun p ↦ Disjoint (cyclicWindow (m i) L p.1) (cyclicWindow (m i) L p.2))
    have hsumR : ((Sdisj i).card : ℝ) + ((Sov i).card : ℝ) = (m i : ℝ) ^ 2 := by
      exact_mod_cast hsum_card
    have hm2_ne : (m i : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_pos.mpr hmi).ne'
    field_simp [hm2_ne]; linarith
  have hmain_lim : Tendsto (fun i ↦ ((Sdisj i).card : ℝ) / (m i : ℝ) ^ 2 * F2 i) l
      (𝓝 (truncatedBeta D L ^ 2)) := by
    simpa only [one_mul] using hSdisj_ratio.mul
      (tendsto_loopDeletion_sum_eq_truncatedBeta_pow hD hC o hR hvt hcard hm_even hm_ratio L 2)
  have hov_lim : Tendsto (fun i ↦ (∑ p ∈ Sov i, f2 i p) / (m i : ℝ) ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun i ↦ div_nonneg
        (Finset.sum_nonneg fun p _ ↦ bridgeExpect_nonneg_of_nonneg _ _ _ fun w ↦
          mul_nonneg (localNoReturnInd_nonneg L w p.1) (localNoReturnInd_nonneg L w p.2))
        (sq_nonneg _)) ?_ hSov_ratio
    filter_upwards [hm_even] with i hev
    have : Nonempty (WalkOfLength (G i) (o i) (o i) (m i)) :=
      nonempty_walkOfLength_self_even (hR i).isRegularOfDegree (by omega) (o i) hev
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    calc ∑ p ∈ Sov i, f2 i p
        ≤ ∑ _p ∈ Sov i, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦
          bridgeExpect_le_one_of_le_one (G i) (o i) (m i) fun w ↦
            (mul_le_mul_of_nonneg_right (localNoReturnInd_le_one L w p.1)
              (localNoReturnInd_nonneg L w p.2)).trans
              (by simpa only [one_mul] using localNoReturnInd_le_one L w p.2)
      _ = ((Sov i).card : ℝ) := by simp
  have htot := hmain_lim.add hov_lim
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hm_even, hgirth.eventually_gt_atTop L,
    hm_top.eventually_gt_atTop (2 * (L + 1))] with i hev hLg hkm
  have hdisj_eq : ∀ p ∈ Sdisj i, f2 i p = F2 i := fun p hp ↦ by
    have hp_disj := (Finset.mem_filter.mp hp).2
    let idx : Fin 2 → ℕ := ![p.1, p.2]
    have hpair : Pairwise fun j₁ j₂ : Fin 2 ↦
        Disjoint (cyclicWindow (m i) L (idx j₁)) (cyclicWindow (m i) L (idx j₂)) :=
      fun j₁ j₂ hne ↦ by
        fin_cases j₁ <;> fin_cases j₂ <;>
          first | exact absurd rfl hne | exact hp_disj | exact hp_disj.symm
    simpa [f2, F2, idx, Fin.prod_univ_two] using lemma_looperasure (hR i).isRegularOfDegree
      (by omega) (hvt i) (o i) ((hR i).not_isAcyclic hD) hev hLg hkm idx hpair
  have hY2_eq : bridgeExpect (G i) (o i) (m i) (fun w ↦ approxRange L w ^ 2) =
      (∑ p ∈ S i, f2 i p) / (m i : ℝ) ^ 2 := by
    have hsq_expand : ∀ w : WalkOfLength (G i) (o i) (o i) (m i), approxRange L w ^ 2 =
        (∑ p ∈ S i, localNoReturnInd L w p.1 * localNoReturnInd L w p.2) / (m i : ℝ) ^ 2 :=
      fun w ↦ by rw [approxRange_def, div_pow, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    simp_rw [hsq_expand, bridgeExpect_div_const, bridgeExpect_sum]; dsimp only [f2]
  rw [hY2_eq]
  have hsplit : ∑ p ∈ S i, f2 i p = (∑ p ∈ Sdisj i, f2 i p) + ∑ p ∈ Sov i, f2 i p :=
    (Finset.sum_filter_add_sum_filter_not (S i)
      (fun p ↦ Disjoint (cyclicWindow (m i) L p.1) (cyclicWindow (m i) L p.2)) (f2 i)).symm
  rw [hsplit, Finset.sum_congr rfl hdisj_eq, Finset.sum_const, nsmul_eq_mul, add_div,
    div_mul_eq_mul_div]

private lemma tendsto_abs_approxRange_sub_error_tail {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : Tendsto (fun i ↦ (G i).girth) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C))
    {L : ℕ} (hL1 : 1 ≤ L) :
    let C₁ : ℝ := max 2 (2 * (1 - rho D)⁻¹)
    ∀ᶠ i in l,
      bridgeExpect (G i) (o i) (m i) (fun w ↦ |approxRange L w - bridgeNormalizedRange w|) ≤
        (L : ℝ) / (m i : ℝ) +
          C₁ * (rho D ^ L + (m i : ℝ) / (Fintype.card (V i) : ℝ) +
            (m i : ℝ) * (Fintype.card (V i) : ℝ) * rho D ^ m i) := by
  classical
  obtain ⟨_, hm_top⟩ := supercritical_card_and_m_atTop hD hC hR hgirth hm_ratio
  filter_upwards [hm_even, hm_top.eventually_gt_atTop (2 * L)] with i hev hLm
  have h1 := bridgeExpect_abs_approxRange_sub_bridgeNormalizedRange_le
    (hR i).isRegularOfDegree (by omega) (hvt i) (o i) hev hL1 hLm
  have h2 := supercritical_middle_sum_le hD (o i) (hR i) (hvt i) hev hL1
  exact h1.trans (add_le_add_right ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc (by omega) (by omega))
    fun _ _ _ ↦ div_nonneg (mul_nonneg (returnProb_nonneg _ _ _) (returnProb_nonneg _ _ _))
      (returnProb_nonneg _ _ _)).trans h2) _)

private lemma tendsto_of_approx_supercritical {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : Tendsto (fun i ↦ (G i).girth) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C))
    (k : ℝ) (hk_nn : 0 ≤ k)
    (f : ∀ i, WalkOfLength (G i) (o i) (o i) (m i) → ℝ)
    (g : ℕ → ∀ i, WalkOfLength (G i) (o i) (o i) (m i) → ℝ)
    (target : ℝ) (approxTarget : ℕ → ℝ)
    (hfg : ∀ L i (w : WalkOfLength (G i) (o i) (o i) (m i)),
      |f i w - g L i w| ≤ k * |approxRange L w - bridgeNormalizedRange w|)
    (happrox_lim : ∀ L : ℕ,
      Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) (g L i)) l (𝓝 (approxTarget L)))
    (htarget_bd : ∀ L : ℕ, |approxTarget L - target| ≤ k * rho D ^ L) :
    Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) (f i)) l (𝓝 target) := by
  obtain ⟨hcard, hm_top⟩ := supercritical_card_and_m_atTop hD hC hR hgirth hm_ratio
  have hm_real_top : Tendsto (fun i ↦ (m i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  let C₁ : ℝ := max 2 (2 * (1 - rho D)⁻¹)
  have hC1_pos : 0 < C₁ := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hρ_pow : Tendsto (fun L : ℕ ↦ k * (C₁ + 1) * rho D ^ L) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (rho_pos hD).le (rho_lt_one hD)).const_mul
        (k * (C₁ + 1))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hρ_pow (ε / 2) (half_pos hε))
  let L : ℕ := max L₀ 1
  have htail_bd : k * (C₁ + 1) * rho D ^ L < ε / 2 := by
    have h := hL₀ L (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (rho_pos hD).le L))] at h
  have hLm_lim : Tendsto (fun i ↦ (L : ℝ) / (m i : ℝ)) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (L : ℝ))).mul
      hm_real_top.inv_tendsto_atTop
  have hY_diff : Tendsto
      (fun i ↦ |bridgeExpect (G i) (o i) (m i) (g L i) - approxTarget L|) l (𝓝 0) := by
    simpa only [sub_self, abs_zero] using ((happrox_lim L).sub_const (approxTarget L)).abs
  have herr_lim :
      Tendsto (fun i ↦
          k * ((L : ℝ) / (m i : ℝ) +
            C₁ * ((m i : ℝ) / (Fintype.card (V i) : ℝ) +
              (m i : ℝ) * (Fintype.card (V i) : ℝ) * rho D ^ m i)) +
            |bridgeExpect (G i) (o i) (m i) (g L i) - approxTarget L|) l (𝓝 0) := by
    simpa using ((hLm_lim.add (((tendsto_div_card_zero_of_ratio hcard hm_ratio).add
      (tendsto_mul_card_mul_rho_pow_zero hD hC hcard hm_ratio)).const_mul C₁)).const_mul k).add
      hY_diff
  filter_upwards [tendsto_abs_approxRange_sub_error_tail hD hC o hR hvt hgirth hm_even hm_ratio
      (le_max_right L₀ 1), (tendsto_order.mp herr_lim).2 (ε / 2) (half_pos hε)] with
      i happrox herr_lt
  have hdiff_fg :
      |bridgeExpect (G i) (o i) (m i) (f i) - bridgeExpect (G i) (o i) (m i) (g L i)| ≤
        k * bridgeExpect (G i) (o i) (m i)
          (fun w ↦ |approxRange L w - bridgeNormalizedRange w|) := by
    rw [← bridgeExpect_sub, ← bridgeExpect_const_mul]
    exact (abs_bridgeExpect_le _ _ _ _).trans (bridgeExpect_le_bridgeExpect _ _ _ (hfg L i))
  have happrox_k := mul_le_mul_of_nonneg_left happrox hk_nn
  have h1 := abs_sub_le (bridgeExpect (G i) (o i) (m i) (f i))
    (bridgeExpect (G i) (o i) (m i) (g L i)) target
  have h2 := abs_sub_le (bridgeExpect (G i) (o i) (m i) (g L i)) (approxTarget L) target
  have htb := htarget_bd L
  have hexp :
      k * ((L : ℝ) / (m i : ℝ) + C₁ * (rho D ^ L + (m i : ℝ) / (Fintype.card (V i) : ℝ) +
            (m i : ℝ) * (Fintype.card (V i) : ℝ) * rho D ^ m i)) +
          |bridgeExpect (G i) (o i) (m i) (g L i) - approxTarget L| + k * rho D ^ L =
        (k * ((L : ℝ) / (m i : ℝ) + C₁ * ((m i : ℝ) / (Fintype.card (V i) : ℝ) +
            (m i : ℝ) * (Fintype.card (V i) : ℝ) * rho D ^ m i)) +
          |bridgeExpect (G i) (o i) (m i) (g L i) - approxTarget L|) +
        k * (C₁ + 1) * rho D ^ L := by ring
  rw [Real.dist_eq]; linarith

/-- First-moment convergence $\mathbb{E}^{\mathrm{br}}_{N,m}[W_m] \to \beta$ under the
hypotheses of Theorem `thm:supercritical`. -/
theorem tendsto_bridgeExpect_bridgeNormalizedRange_supercritical {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : Tendsto (fun i ↦ (G i).girth) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C)) :
    Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) bridgeNormalizedRange) l (𝓝 (beta D)) := by
  refine tendsto_of_approx_supercritical hD hC o hR hvt hgirth hm_even hm_ratio 1 zero_le_one
    (fun _ w ↦ bridgeNormalizedRange w) (fun L _ w ↦ approxRange L w) (beta D) (truncatedBeta D)
    (fun L _ w ↦ by rw [one_mul, abs_sub_comm])
    (tendsto_bridgeExpect_approxRange_supercritical hD hC o hR hvt hgirth hm_even hm_ratio)
    (fun L ↦ by rw [one_mul]; exact abs_truncatedBeta_sub_beta_le hD L)

private lemma abs_sq_sub_sq_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a ^ 2 - b ^ 2| ≤ 2 * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
    abs_of_nonneg (add_nonneg ha0 hb0), mul_comm 2 _]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- Second-moment convergence $\mathbb{E}^{\mathrm{br}}_{N,m}[W_m^2] \to \beta^2$ under the
hypotheses of Theorem `thm:supercritical`. -/
theorem tendsto_bridgeExpect_bridgeNormalizedRange_sq_supercritical {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {C : ℝ} (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : Tendsto (fun i ↦ (G i).girth) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C)) :
    Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) (fun w ↦ bridgeNormalizedRange w ^ 2)) l
      (𝓝 (beta D ^ 2)) := by
  refine tendsto_of_approx_supercritical hD hC o hR hvt hgirth hm_even hm_ratio 2 (by norm_num)
    (fun _ w ↦ bridgeNormalizedRange w ^ 2) (fun L _ w ↦ approxRange L w ^ 2) (beta D ^ 2)
    (fun L ↦ truncatedBeta D L ^ 2) ?_
    (tendsto_bridgeExpect_approxRange_sq_supercritical hD hC o hR hvt hgirth hm_even hm_ratio) ?_
  · intro L _ w
    rw [abs_sub_comm (approxRange L w)]
    exact abs_sq_sub_sq_le (bridgeNormalizedRange_nonneg w) (bridgeNormalizedRange_le_one w)
      (approxRange_nonneg L w) (approxRange_le_one L w)
  · intro L
    have hβ_pos := beta_pos hD
    have h1 := abs_sq_sub_sq_le (hβ_pos.le.trans (beta_le_truncatedBeta hD L))
      (truncatedBeta_le_one D L) hβ_pos.le (beta_lt_one hD).le
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_truncatedBeta_sub_beta_le hD L) (by norm_num))

/-- Theorem `thm:supercritical` (`R-bridges.tex`, lines 283--289 and 978--1014): assuming only that
$G_i$ is $D$-regular Ramanujan ($3 \le D$) and vertex-transitive, its girth $g_i \to \infty$, and
$m_i / \log |V_i| \to C \in (\gamma^{-1}, \infty)$ along even bridge lengths, the normalized range
$W_{m_i}$ converges in bridge probability to $\beta$. -/
theorem theorem_supercritical {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D) {C : ℝ}
    (hC : (gamma D)⁻¹ < C) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : Tendsto (fun i ↦ (G i).girth) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hm_ratio : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 C)) :
    TendstoInBridgeProb l G o m (fun _ w ↦ bridgeNormalizedRange w) (beta D) := by
  classical
  refine tendstoInBridgeProb_of_tendsto_sq ?_
  have h1 := tendsto_bridgeExpect_bridgeNormalizedRange_supercritical hD hC o hR hvt hgirth
    hm_even hm_ratio
  have h2 := tendsto_bridgeExpect_bridgeNormalizedRange_sq_supercritical hD hC o hR hvt hgirth
    hm_even hm_ratio
  have hsq : Tendsto (fun i ↦
      bridgeExpect (G i) (o i) (m i) (fun w ↦ bridgeNormalizedRange w ^ 2) -
        2 * beta D * bridgeExpect (G i) (o i) (m i) bridgeNormalizedRange + beta D ^ 2) l
      (𝓝 (beta D ^ 2 - 2 * beta D * beta D + beta D ^ 2)) :=
    (h2.sub (h1.const_mul (2 * beta D))).add tendsto_const_nhds
  rw [show beta D ^ 2 - 2 * beta D * beta D + beta D ^ 2 = 0 by ring] at hsq
  refine hsq.congr' ?_
  filter_upwards [hm_even] with i hev
  have : Nonempty (WalkOfLength (G i) (o i) (o i) (m i)) :=
    nonempty_walkOfLength_self_even (hR i).isRegularOfDegree (by omega) (o i) hev
  have hexp : (fun w : WalkOfLength (G i) (o i) (o i) (m i) ↦
        (bridgeNormalizedRange w - beta D) ^ 2) =
      fun w ↦ bridgeNormalizedRange w ^ 2 - 2 * beta D * bridgeNormalizedRange w + beta D ^ 2 := by
    ext w; ring
  rw [hexp, bridgeExpect_add, bridgeExpect_sub, bridgeExpect_const_mul, bridgeExpect_const]

end SupercriticalTheorem

/-! ### 4. Joint Non-Vacuity Sanity Checks -/

section NonVacuity

private lemma fin4_top_not_isBipartite : ¬ (⊤ : SimpleGraph (Fin 4)).IsBipartite := by
  rintro ⟨col⟩
  have h01 : col 0 ≠ col 1 := col.valid (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
  have h02 : col 0 ≠ col 2 := col.valid (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
  have h12 : col 1 ≠ col 2 := col.valid (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
  omega

private lemma fin4_top_girth_eq_three : (⊤ : SimpleGraph (Fin 4)).girth = 3 :=
  SimpleGraph.girth_top (by norm_num)

private lemma tendsto_log_nat_atTop :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log_nat :
    Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Real.tendsto_log_atTop.comp tendsto_log_nat_atTop)
  refine h1.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with N hLN
  dsimp only [Function.comp_def]
  rw [pow_one, Real.exp_neg, Real.exp_log hLN, div_eq_mul_inv]

private lemma tendsto_criticalCenter_div_log_nat {D : ℕ} (hD : 3 ≤ D) (a : ℝ) :
    Tendsto (fun N : ℕ ↦ criticalCenter D a N / Real.log (N : ℝ)) atTop (𝓝 (gamma D)⁻¹) := by
  have hγ_pos : 0 < gamma D := gamma_pos hD
  let K : ℝ := Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / a)
  have hK_lim : Tendsto (fun N : ℕ ↦ K / Real.log (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := K)).mul tendsto_log_nat_atTop.inv_tendsto_atTop
  have hlim : Tendsto (fun N : ℕ ↦
        (1 - (3 / 2 : ℝ) * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) +
          K / Real.log (N : ℝ)) / gamma D) atTop (𝓝 (gamma D)⁻¹) := by
    simpa [one_div] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_log_log_div_log_nat.const_mul (3 / 2 : ℝ))).add hK_lim).div_const (gamma D)
  refine hlim.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with N hLN
  rw [criticalCenter_def]; dsimp only [K]; field_simp [hγ_pos.ne', hLN.ne']

private lemma tendsto_even_ceil_div_log {C : ℝ} (hC : 0 < C) :
    let m : ℕ → ℕ := fun N ↦ 2 * Nat.ceil (C * Real.log (N : ℝ) / 2)
    (∀ N, Even (m N)) ∧ Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 C) := by
  intro m
  refine ⟨fun N ↦ even_two_mul _, ?_⟩
  have hhi : Tendsto (fun N : ℕ ↦ C + 2 / Real.log (N : ℝ)) atTop (𝓝 C) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_nat_atTop.inv_tendsto_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with N hLN
    rw [le_div_iff₀ hLN]
    have hceil := Nat.le_ceil (C * Real.log (N : ℝ) / 2)
    dsimp only [m]; push_cast; linarith
  · filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with N hLN
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ C * Real.log (N : ℝ) / 2)
    dsimp only [m]; push_cast
    have hmul : (2 : ℝ) * (Nat.ceil (C * Real.log (N : ℝ) / 2) : ℝ) ≤
        C * Real.log (N : ℝ) + 2 := by linarith
    calc (2 : ℝ) * (Nat.ceil (C * Real.log (N : ℝ) / 2) : ℝ) / Real.log (N : ℝ)
        ≤ (C * Real.log (N : ℝ) + 2) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hmul hLN.le
      _ = C + 2 / Real.log (N : ℝ) := by rw [add_div, mul_div_cancel_right₀ _ hLN.ne']

private lemma tendsto_mul_log_of_div_log {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto (fun N ↦ f N / Real.log (N : ℝ)) atTop (𝓝 c)) :
    (0 < c → Tendsto f atTop atTop) ∧ (c < 0 → Tendsto f atTop atBot) := by
  have hcon : ∀ᶠ N in atTop, f N / Real.log (N : ℝ) * Real.log (N : ℝ) = f N := by
    filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with N hLN
    exact div_mul_cancel₀ _ hLN.ne'
  exact ⟨fun hc ↦ (hf.pos_mul_atTop hc tendsto_log_nat_atTop).congr' hcon,
    fun hc ↦ (hf.neg_mul_atTop hc tendsto_log_nat_atTop).congr' hcon⟩

/-- Joint non-vacuity sanity check:
1. `K_4 = (⊤ : SimpleGraph (Fin 4))` provides a concrete vertex-transitive $3$-regular Ramanujan
   graph with `girth = 3`, `bipartiteFactor = 1`, and `stationaryWeight = 1 / 4`.
2. For all `3 ≤ D`, `0 < a`, `0 < c`, `0 < b < B`, and `(gamma D)⁻¹ < C`, all hypotheses
   (girth cutoff `L < c * log N`, band `[b log N, B log N]`, critical window `|m - m*| ≤ 2`,
   subcritical regime `m_sub - m* → -∞`, and supercritical regime `m_sup / log N → C` with
   `m_sup - m* → +∞`) are jointly realized along even walk lengths. -/
theorem nonvacuity_checks :
    (IsRamanujan (⊤ : SimpleGraph (Fin 4)) 3 ∧
      (⊤ : SimpleGraph (Fin 4)).IsVertexTransitive ∧
      (⊤ : SimpleGraph (Fin 4)).girth = 3 ∧
      bipartiteFactor (⊤ : SimpleGraph (Fin 4)) = 1 ∧
      stationaryWeight (⊤ : SimpleGraph (Fin 4)) = 1 / 4) ∧
    (∀ (D : ℕ), 3 ≤ D → ∀ (a c b B C : ℝ), 0 < a → 0 < c → 0 < b → b < B →
      (gamma D)⁻¹ < C →
      (∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        (∃ L : ℕ, 1 ≤ L ∧ (L : ℝ) < c * Real.log (N : ℝ)) ∧
        (∃ m : ℕ, Even m ∧ b * Real.log (N : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ B * Real.log (N : ℝ)) ∧
        (∃ m : ℕ, Even m ∧ |(m : ℝ) - criticalCenter D a N| ≤ 2)) ∧
      (∃ m_sub m_sup : ℕ → ℕ,
        (∀ N, Even (m_sub N)) ∧
        Tendsto (fun N : ℕ ↦ (m_sub N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 ((gamma D)⁻¹ / 2)) ∧
        Tendsto (fun N : ℕ ↦ (m_sub N : ℝ) - criticalCenter D a N) atTop atBot ∧
        (∀ N, Even (m_sup N)) ∧
        Tendsto (fun N : ℕ ↦ (m_sup N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 C) ∧
        Tendsto (fun N : ℕ ↦ (m_sup N : ℝ) - criticalCenter D a N) atTop atTop)) := by
  refine ⟨?_, fun D hD a c b B C ha hc hb hbB hC ↦ ?_⟩
  · refine ⟨isRamanujan_top_fin_four.1, isRamanujan_top_fin_four.2, fin4_top_girth_eq_three,
      bipartiteFactor_of_not_isBipartite fin4_top_not_isBipartite, ?_⟩
    rw [stationaryWeight_def, bipartiteFactor_of_not_isBipartite fin4_top_not_isBipartite,
      Fintype.card_fin]
    norm_num
  · have hγinv_pos : 0 < (gamma D)⁻¹ := inv_pos.mpr (gamma_pos hD)
    have hC_pos : 0 < C := hγinv_pos.trans hC
    have hcrit_div := tendsto_criticalCenter_div_log_nat hD a
    have hcrit_top := (tendsto_mul_log_of_div_log hcrit_div).1 hγinv_pos
    obtain ⟨N₀, hN₀_spec⟩ := eventually_atTop.mp (eventually_ge_atTop 2 |>.and
      ((tendsto_log_nat_atTop.const_mul_atTop hc).eventually_gt_atTop 1 |>.and
      ((tendsto_log_nat_atTop.const_mul_atTop (sub_pos.mpr hbB)).eventually_ge_atTop 2 |>.and
      (hcrit_top.eventually_ge_atTop 0))))
    refine ⟨⟨max N₀ 2, le_max_right _ _, fun N hN ↦ ?_⟩, ?_⟩
    · obtain ⟨_, hcL, hBb, hcr⟩ := hN₀_spec N ((le_max_left _ _).trans hN)
      have hLN : 0 < Real.log (N : ℝ) := by nlinarith
      refine ⟨⟨1, le_refl 1, by simpa using hcL⟩, ?_, ?_⟩
      · refine ⟨2 * Nat.ceil (b * Real.log (N : ℝ) / 2), even_two_mul _, ?_, ?_⟩
        · have := Nat.le_ceil (b * Real.log (N : ℝ) / 2); push_cast; linarith
        · have := Nat.ceil_lt_add_one (by positivity : 0 ≤ b * Real.log (N : ℝ) / 2)
          push_cast; linarith
      · refine ⟨2 * Nat.floor (criticalCenter D a N / 2), even_two_mul _, ?_⟩
        have := Nat.floor_le (by positivity : 0 ≤ criticalCenter D a N / 2)
        have := Nat.lt_floor_add_one (criticalCenter D a N / 2)
        push_cast; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    let m_sub : ℕ → ℕ := fun N ↦ 2 * Nat.ceil (((gamma D)⁻¹ / 2) * Real.log (N : ℝ) / 2)
    let m_sup : ℕ → ℕ := fun N ↦ 2 * Nat.ceil (C * Real.log (N : ℝ) / 2)
    obtain ⟨hsub_ev, hsub_ratio⟩ := tendsto_even_ceil_div_log (half_pos hγinv_pos)
    obtain ⟨hsup_ev, hsup_ratio⟩ := tendsto_even_ceil_div_log hC_pos
    have hsub_bot := (tendsto_mul_log_of_div_log ((hsub_ratio.sub hcrit_div).congr'
      (Filter.Eventually.of_forall fun N ↦ (sub_div _ _ _).symm))).2 (by linarith)
    have hsup_top := (tendsto_mul_log_of_div_log ((hsup_ratio.sub hcrit_div).congr'
      (Filter.Eventually.of_forall fun N ↦ (sub_div _ _ _).symm))).1 (sub_pos.mpr hC)
    exact ⟨m_sub, m_sup, hsub_ev, hsub_ratio, hsub_bot, hsup_ev, hsup_ratio, hsup_top⟩

end NonVacuity

end Papers.arxiv_2609_35213
