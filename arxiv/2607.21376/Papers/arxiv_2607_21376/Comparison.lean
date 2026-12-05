module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xianqiang Li and Zhuowei Liu, "Equivalence of Sofic p-Metric Mean Dimensions and a Tame-Metric
Variational Formula", arXiv:2607.21376v1 (2026-07-23), https://arxiv.org/abs/2607.21376v1.
Original paper copyright (c) 2026 Xianqiang Li and Zhuowei Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Topology.MetricSpace.TameMetric.GrowthExponent
public import PaperLib.Topology.MetricSpace.TameMetric.ProductSpanning
public import Papers.arxiv_2607_21376.Defs
public import Papers.arxiv_2607_21376.ScaleChange

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sparse-Coordinate Comparison and Exponent Equivalence under Tame or Finite Growth

This module establishes the sparse-coordinate scale-entropy inequality comparing the $\ell^\infty$
and $\ell^1$ averaged product metrics (Equation (3.8)), deduces the equality of all fixed-metric
sofic $p$-metric mean dimensions ($1 \le p \le \infty$) for compatible metrics with tame growth of
covering numbers (Proposition 3.5), proves the quantitative endpoint comparison with factor
$1 + \beta(X, \rho)$ for metrics of finite covering-growth exponent (Proposition 3.8), and
instantiates the quantitative bound on the Cantor cube $\mathbb{N} \to \mathrm{Bool}$ equipped with
metrics realizing every prescribed positive exponent $b > 0$ (Example 3.9).

## Main declarations

- `Papers.arxiv_2607_21376.soficScaleEntropy_top_le_one_add`: sparse-coordinate scale-entropy
  comparison $h_{\Sigma, \infty}(2 \varepsilon^\alpha, \rho) \le h_{\Sigma, 1}(\varepsilon, \rho) +
  \mathcal{H}(\varepsilon^{1 - \alpha}) + \varepsilon^{1 - \alpha} \log S_{\varepsilon^\alpha}(X,
  \rho)$ (Equation (3.8)).
- `Papers.arxiv_2607_21376.lowerSoficMetricMeanDim_eq_of_hasTameCoveringGrowth`,
  `Papers.arxiv_2607_21376.upperSoficMetricMeanDim_eq_of_hasTameCoveringGrowth`: equality of
  lower and upper fixed-metric sofic $p$-metric mean dimensions across $1 \le p \le \infty$ under
  tame covering growth (Proposition 3.5).
- `Papers.arxiv_2607_21376.lowerSoficMetricMeanDim_quantitative_comparison`,
  `Papers.arxiv_2607_21376.upperSoficMetricMeanDim_quantitative_comparison`: quantitative endpoint
  comparison $\mathrm{mdim}_{\Sigma, 1} \le \mathrm{mdim}_{\Sigma, p} \le \mathrm{mdim}_{\Sigma,
  \infty} \le (1 + \beta(X, \rho)) \mathrm{mdim}_{\Sigma, 1}$ when $\beta(X, \rho) < \infty$
  (Proposition 3.8).
- `Papers.arxiv_2607_21376.cantor_prescribed_beta_quantitative_comparison`: instantiation of the
  quantitative comparison on $(\mathbb{N} \to \mathrm{Bool}, \rho_b)$ with factor $1 + b$ for
  every $b > 0$ (Example 3.9).

## Source correspondence

Corresponds to `main.tex` (Section 3, Equation (3.8), Propositions 3.5 and 3.8, and Example 3.9).
-/

public section

open Bornology Filter Set Topology PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_21376

section Helpers

private lemma ereal_add_coe_sub_coe (x : EReal) (c : ℝ) :
    (x + (c : EReal)) + ((-c : ℝ) : EReal) = x := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    norm_cast
    ring

private lemma ereal_bot_div_nat_pos {d : ℕ} (hd : 0 < d) :
    (⊥ : EReal) / ((d : ℕ) : EReal) = ⊥ := by
  have hd_pos : (0 : EReal) < ((d : ℕ) : EReal) := by exact_mod_cast hd
  have hd_top : ((d : ℕ) : EReal) ≠ ⊤ := EReal.natCast_ne_top d
  exact EReal.bot_div_of_pos_ne_top hd_pos hd_top

private lemma limsup_add_coe_add_le {u g : ℕ → EReal} {c : ℝ}
    (hg : Tendsto g atTop (𝓝 (0 : EReal))) :
    Filter.limsup (fun i ↦ u i + (c : EReal) + g i) atTop ≤
      Filter.limsup u atTop + (c : EReal) := by
  refine le_of_forall_gt fun z hz ↦ ?_
  have hz_ne_bot : (⊥ : EReal) < z := bot_le.trans_lt hz
  obtain ⟨r, hr_u, hrc_z⟩ :
      ∃ r : ℝ, Filter.limsup u atTop < (r : EReal) ∧ (((r + c : ℝ)) : EReal) < z := by
    induction hlim : Filter.limsup u atTop using EReal.rec with
    | bot =>
      obtain ⟨w, _, hw_z⟩ := EReal.exists_between_coe_real hz_ne_bot
      refine ⟨w - c, EReal.bot_lt_coe _, ?_⟩
      simpa [sub_add_cancel] using hw_z
    | top =>
      rw [hlim, EReal.top_add_coe] at hz
      exact False.elim (not_top_lt hz)
    | coe L =>
      rw [hlim, ← EReal.coe_add] at hz
      obtain ⟨w, hLc_w, hw_z⟩ := EReal.exists_between_coe_real hz
      have hLc_w_real : L + c < w := EReal.coe_lt_coe_iff.mp hLc_w
      refine ⟨w - c, EReal.coe_lt_coe_iff.mpr (by linarith), ?_⟩
      simpa [sub_add_cancel] using hw_z
  obtain ⟨w', hrc_w', hw'_z⟩ := EReal.exists_between_coe_real hrc_z
  have hε_pos : 0 < w' - (r + c) := by
    have hlt : r + c < w' := EReal.coe_lt_coe_iff.mp hrc_w'
    linarith
  have hu_ev : ∀ᶠ i in atTop, u i < (r : EReal) :=
    Filter.eventually_lt_of_limsup_lt hr_u
  have hg_ev : ∀ᶠ i in atTop, g i < ((w' - (r + c) : ℝ) : EReal) :=
    hg.eventually (gt_mem_nhds (EReal.coe_pos.mpr hε_pos))
  have hbound_ev : ∀ᶠ i in atTop, u i + (c : EReal) + g i ≤ (w' : EReal) := by
    filter_upwards [hu_ev, hg_ev] with i hui hgi
    have h1 : u i + (c : EReal) ≤ (r : EReal) + (c : EReal) := by gcongr
    calc
      u i + (c : EReal) + g i ≤ (r : EReal) + (c : EReal) + ((w' - (r + c) : ℝ) : EReal) :=
        add_le_add h1 hgi.le
      _ = (w' : EReal) := by
        norm_cast
        ring
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hbound_ev).trans_lt hw'_z

private lemma tendsto_log_deg_add_one_div_deg {Γ : Type*} [Group Γ] (S : Group.SoficApproxSeq Γ) :
    Tendsto (fun i : ℕ ↦ ((Real.log ((S.deg i : ℝ) + 1) / (S.deg i : ℝ) : ℝ) : EReal))
      atTop (𝓝 (0 : EReal)) := by
  have hdeg_top : Tendsto (fun i : ℕ ↦ (S.deg i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.tendsto_deg
  have hdeg1_top : Tendsto (fun i : ℕ ↦ (S.deg i : ℝ) + 1) atTop atTop :=
    hdeg_top.atTop_add tendsto_const_nhds
  have hlog_div :
      Tendsto (fun i : ℕ ↦ Real.log ((S.deg i : ℝ) + 1) / ((S.deg i : ℝ) + 1))
        atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hdeg1_top
  have hratio : Tendsto (fun i : ℕ ↦ ((S.deg i : ℝ) + 1) / (S.deg i : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun i : ℕ ↦ (S.deg i : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdeg_top
    have h1 : Tendsto (fun i : ℕ ↦ 1 + (S.deg i : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    refine h1.congr' ?_
    filter_upwards [S.eventually_deg_pos] with i hi
    have hpos : (S.deg i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
    field_simp
  have hprod :
      Tendsto (fun i : ℕ ↦ Real.log ((S.deg i : ℝ) + 1) / (S.deg i : ℝ)) atTop (𝓝 0) := by
    have hmul := hlog_div.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [S.eventually_deg_pos] with i hi
    have hpos : (S.deg i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
    have hpos1 : (S.deg i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  simpa only [Function.comp_def, EReal.coe_zero] using
    continuous_coe_real_ereal.continuousAt.tendsto.comp hprod

private lemma soficScaleEntropy_eq_bot_of_isEmpty {Γ : Type*} [Group Γ] {X : Type*}
    [MulAction Γ X] [IsEmpty X] (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (ε : ℝ) :
    soficScaleEntropy S ρ p hp ε = ⊥ := by
  refine le_bot_iff.mp ?_
  refine (soficScaleEntropy_le_limsup S ρ p hp ε (Finset.singleton_nonempty 1) zero_lt_one).trans ?_
  have hev : (fun i : ℕ ↦
      @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
        ε (soficMicrostateSet ρ {1} 1 (S.map i)) / ((S.deg i : ℕ) : EReal)) =ᶠ[atTop]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [S.eventually_deg_pos] with i hi
    have hemp : soficMicrostateSet ρ {1} 1 (S.map i) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun f _ ↦ IsEmpty.false (f ⟨0, hi⟩)
    rw [hemp, @logOpenSpanNumber_empty (Fin (S.deg i) → X)
      (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp), ereal_bot_div_nat_pos hi]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

private lemma eventually_microstateSet_eq_empty_of_limsup_lt_zero
    {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (F : Finset Γ) (δ : ℝ)
    (hlt : Filter.limsup (fun i : ℕ ↦
      @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
        ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal)) atTop < 0) :
    ∀ᶠ i in atTop, soficMicrostateSet ρ F δ (S.map i) = ∅ := by
  have hev_lt : ∀ᶠ i in atTop,
      @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
        ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal) < 0 :=
    Filter.eventually_lt_of_limsup_lt hlt
  filter_upwards [hev_lt, S.eventually_deg_pos] with i hi_lt hi_pos
  have hd_pos : (0 : EReal) < ((S.deg i : ℕ) : EReal) := by exact_mod_cast hi_pos
  rcases (soficMicrostateSet ρ F δ (S.map i)).eq_empty_or_nonempty with hemp | hneA
  · exact hemp
  · exfalso
    have h0 := @zero_le_logOpenSpanNumber (Fin (S.deg i) → X)
      (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp) ε _ hneA hε
    have hdiv0 : (0 : EReal) ≤
        @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
          ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal) := by
      simpa using EReal.div_le_div_right_of_nonneg hd_pos.le h0
    exact not_lt_of_ge hdiv0 hi_lt

private lemma soficScaleEntropy_eq_bot_of_pos {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hbot : soficScaleEntropy S ρ p hp ε₀ = ⊥) :
    soficScaleEntropy S ρ p hp ε = ⊥ := by
  have hlt0 : soficScaleEntropy S ρ p hp ε₀ < 0 := hbot ▸ EReal.bot_lt_coe 0
  rw [soficScaleEntropy_def, iInf_lt_iff] at hlt0
  obtain ⟨F, hlt0⟩ := hlt0
  rw [iInf_lt_iff] at hlt0
  obtain ⟨hF, hlt0⟩ := hlt0
  rw [iInf_lt_iff] at hlt0
  obtain ⟨δ, hlt0⟩ := hlt0
  rw [iInf_lt_iff] at hlt0
  obtain ⟨hδ, hlim_lt⟩ := hlt0
  have hemp_ev := eventually_microstateSet_eq_empty_of_limsup_lt_zero S ρ p hp hε₀ F δ hlim_lt
  refine le_bot_iff.mp ((soficScaleEntropy_le_limsup S ρ p hp ε hF hδ).trans ?_)
  have hev_bot : (fun i : ℕ ↦
      @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
        ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal)) =ᶠ[atTop]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [hemp_ev, S.eventually_deg_pos] with i hemp hi_pos
    rw [hemp, @logOpenSpanNumber_empty (Fin (S.deg i) → X)
      (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp), ereal_bot_div_nat_pos hi_pos]
  rw [Filter.limsup_congr hev_bot, Filter.limsup_const]

private lemma zero_le_soficScaleEntropy_of_ne_bot {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (ρ : PseudoMetricSpace X) (p : ℝ≥0∞) (hp : 1 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (hne : soficScaleEntropy S ρ p hp ε ≠ ⊥) :
    (0 : EReal) ≤ soficScaleEntropy S ρ p hp ε := by
  rw [soficScaleEntropy_def] at hne ⊢
  refine le_iInf₂ fun F hF ↦ le_iInf₂ fun δ hδ ↦ ?_
  have hlim_ne_bot :
      Filter.limsup (fun i : ℕ ↦
        @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
          ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal)) atTop ≠ ⊥ := by
    intro hbot
    apply hne
    refine le_bot_iff.mp ?_
    exact (iInf₂_le_of_le F hF (iInf₂_le δ hδ)).trans_eq hbot
  by_contra! hlt
  have hemp_ev := eventually_microstateSet_eq_empty_of_limsup_lt_zero S ρ p hp hε F δ hlt
  have hev_bot : (fun i : ℕ ↦
      @logOpenSpanNumber (Fin (S.deg i) → X) (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp)
        ε (soficMicrostateSet ρ F δ (S.map i)) / ((S.deg i : ℕ) : EReal)) =ᶠ[atTop]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [hemp_ev, S.eventually_deg_pos] with i hemp hi_pos
    rw [hemp, @logOpenSpanNumber_empty (Fin (S.deg i) → X)
      (Metric.lpAvgPseudoMetricSpace (S.deg i) p hp), ereal_bot_div_nat_pos hi_pos]
  apply hlim_ne_bot
  rw [Filter.limsup_congr hev_bot, Filter.limsup_const]

end Helpers

/-! ### Sparse-Coordinate Scale-Entropy Comparison (Equation (3.8)) -/

section ScaleEntropyComparison

/-- **Sparse-coordinate scale-entropy inequality (Equation (3.8))**: for any compatible metric `m`
on a compact space `X`, $0 < \alpha < 1$, and $0 < \varepsilon < 1$ with
$\varepsilon^{1 - \alpha} \le 1/2$,
$$h_{\Sigma, \infty}(2\varepsilon^\alpha, \rho) \le h_{\Sigma, 1}(\varepsilon, \rho) +
\mathcal{H}(\varepsilon^{1 - \alpha}) + \varepsilon^{1 - \alpha} \log S_{\varepsilon^\alpha}(X,
\rho).$$ -/
theorem soficScaleEntropy_top_le_one_add
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hθhalf : ε ^ (1 - α) ≤ 1 / 2) :
    soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top (2 * ε ^ α) ≤
      soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl ε +
        (Real.binEntropy (ε ^ (1 - α)) : EReal) +
        ((ε ^ (1 - α) * Real.log
          ((@Metric.openSpanNumber X m.toPseudoMetricSpace (ε ^ α) Set.univ).toNat : ℝ) : ℝ) :
          EReal) := by
  by_cases hX : Nonempty X
  · let η : ℝ := ε ^ α
    let θ : ℝ := ε ^ (1 - α)
    have hη_Ioo : η ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hε0 α, Real.rpow_lt_one hε0.le hε1 hα0⟩
    have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hε0 (1 - α), Real.rpow_lt_one hε0.le hε1 (sub_pos.mpr hα1)⟩
    have hη0 : 0 < η := hη_Ioo.1
    have hθ0 : 0 < θ := hθ_Ioo.1
    have hε_le : ε ≤ θ * η := by
      dsimp only [θ, η]
      rw [← Real.rpow_add hε0, sub_add_cancel, Real.rpow_one]
    have hcomp_m : @CompactSpace X m.toUniformSpace.toTopologicalSpace := hm ▸ ‹CompactSpace X›
    have htb : @TotallyBounded X m.toUniformSpace Set.univ :=
      (@CompactSpace.isCompact_univ X m.toUniformSpace.toTopologicalSpace hcomp_m).totallyBounded
    let Sη : ℕ∞ := @Metric.openSpanNumber X m.toPseudoMetricSpace η Set.univ
    have hSη_ge1 : (1 : ℕ∞) ≤ Sη :=
      @Metric.one_le_openSpanNumber X m.toPseudoMetricSpace η Set.univ Set.univ_nonempty hη0
    have hSη_ne_top : Sη ≠ ⊤ :=
      @Metric.openSpanNumber_ne_top_of_totallyBounded X m.toPseudoMetricSpace η Set.univ hη0 htb
    let sNat : ℕ := Sη.toNat
    have hsNat_ge1 : 1 ≤ sNat := by
      have h1 := ENat.toNat_le_toNat hSη_ge1 hSη_ne_top
      simpa [sNat] using h1
    have hsNat_coe : (sNat : ℕ∞) = Sη := ENat.natCast_toNat hSη_ne_top
    have hsNat_real_ge1 : (1 : ℝ) ≤ (sNat : ℝ) := Nat.one_le_cast.mpr hsNat_ge1
    let cErr : ℝ := Real.binEntropy θ + θ * Real.log (sNat : ℝ)
    have htarget :
        soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top (2 * η) + ((-cErr : ℝ) : EReal) ≤
          soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl ε := by
      nth_rw 2 [soficScaleEntropy_def]
      refine le_iInf₂ fun F hF ↦ le_iInf₂ fun δ hδ ↦ ?_
      have hlim_le :
          Filter.limsup
            (fun i : ℕ ↦
              @logOpenSpanNumber (Fin (S.deg i) → X)
                (Metric.lpAvgPseudoMetricSpace (S.deg i) ⊤ le_top)
                (2 * η) (soficMicrostateSet m.toPseudoMetricSpace F δ (S.map i)) /
                ((S.deg i : ℕ) : EReal)) atTop ≤
          Filter.limsup
            (fun i : ℕ ↦
              @logOpenSpanNumber (Fin (S.deg i) → X)
                (Metric.lpAvgPseudoMetricSpace (S.deg i) 1 le_rfl)
                ε (soficMicrostateSet m.toPseudoMetricSpace F δ (S.map i)) /
                ((S.deg i : ℕ) : EReal)) atTop + (cErr : EReal) := by
        refine (Filter.limsup_le_limsup ?_).trans
          (limsup_add_coe_add_le (tendsto_log_deg_add_one_div_deg S))
        filter_upwards [S.eventually_deg_pos] with i hi
        let d : ℕ := S.deg i
        have hd_pos : 0 < d := hi
        have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have hd_epos : (0 : EReal) < ((d : ℕ) : EReal) := by exact_mod_cast hd_pos
        let A : Set (Fin d → X) := soficMicrostateSet m.toPseudoMetricSpace F δ (S.map i)
        rcases A.eq_empty_or_nonempty with hemp | hAne
        · have hemp' : soficMicrostateSet m.toPseudoMetricSpace F δ (S.map i) = ∅ := hemp
          rw [hemp', @logOpenSpanNumber_empty (Fin (S.deg i) → X)
            (Metric.lpAvgPseudoMetricSpace (S.deg i) ⊤ le_top), ereal_bot_div_nat_pos hi]
          exact bot_le
        · let Ntop : ℕ∞ :=
            @Metric.openSpanNumber (Fin d → X) (Metric.lpAvgPseudoMetricSpace d ⊤ le_top) (2 * η) A
          let N1 : ℕ∞ :=
            @Metric.openSpanNumber (Fin d → X) (Metric.lpAvgPseudoMetricSpace d 1 le_rfl) ε A
          have hN1_ge1 : (1 : ℕ∞) ≤ N1 :=
            @Metric.one_le_openSpanNumber (Fin d → X)
              (Metric.lpAvgPseudoMetricSpace d 1 le_rfl) ε A hAne hε0
          have hN1_ne0 : N1 ≠ 0 := (zero_lt_one.trans_le hN1_ge1).ne'
          by_cases hN1_top : N1 = ⊤
          · have hlog1_top :
                @logOpenSpanNumber (Fin d → X) (Metric.lpAvgPseudoMetricSpace d 1 le_rfl) ε A =
                  ⊤ := by
              rw [@logOpenSpanNumber_def (Fin d → X) (Metric.lpAvgPseudoMetricSpace d 1 le_rfl)]
              dsimp only
              rw [ite_eq_right hN1_ne0, ite_eq_left hN1_top]
            rw [hlog1_top, EReal.top_div_of_pos_ne_top hd_epos (EReal.natCast_ne_top d),
              EReal.top_add_coe, EReal.top_add_coe]
            exact le_top
          · have hsparse := @Metric.openSpanNumber_lpAvg_top_le_sparse X m.toPseudoMetricSpace
              d A ε η θ hη0 hθ0.le hε_le
            let K : ℕ :=
              ∑ j ∈ Finset.range (Nat.floor (θ * (d : ℝ)) + 1), d.choose j * sNat ^ j
            have hsum_eq :
                (∑ j ∈ Finset.range (Nat.floor (θ * (d : ℝ)) + 1),
                  (d.choose j : ℕ∞) * Sη ^ j) = (K : ℕ∞) := by
              rw [← hsNat_coe]
              push_cast [K]
              rfl
            have hNtop_le : Ntop ≤ N1 * (K : ℕ∞) := by
              simpa only [Ntop, N1, Sη, hsum_eq] using hsparse
            have hNtop_ge1 : (1 : ℕ∞) ≤ Ntop :=
              @Metric.one_le_openSpanNumber (Fin d → X)
                (Metric.lpAvgPseudoMetricSpace d ⊤ le_top) (2 * η) A hAne (by positivity)
            have hNtop_ne0 : Ntop ≠ 0 := (zero_lt_one.trans_le hNtop_ge1).ne'
            have hNtop_ne_top : Ntop ≠ ⊤ :=
              ne_top_of_le_ne_top (WithTop.mul_ne_top hN1_top (ENat.natCast_ne_top K)) hNtop_le
            have hK_ge1 : 1 ≤ K := by
              have h0 : 0 ∈ Finset.range (Nat.floor (θ * (d : ℝ)) + 1) :=
                Finset.mem_range.mpr (Nat.succ_pos _)
              have hle0 := Finset.single_le_sum
                (f := fun j ↦ d.choose j * sNat ^ j) (fun _ _ ↦ Nat.zero_le _) h0
              simpa using hle0
            have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
            have hN1_toNat_pos : 0 < N1.toNat := ENat.toNat_pos hN1_ne0 hN1_top
            have hN1_toNat_rpos : (0 : ℝ) < (N1.toNat : ℝ) := Nat.cast_pos.mpr hN1_toNat_pos
            have hNtop_toNat_pos : 0 < Ntop.toNat := ENat.toNat_pos hNtop_ne0 hNtop_ne_top
            have hNtop_toNat_rpos : (0 : ℝ) < (Ntop.toNat : ℝ) := Nat.cast_pos.mpr hNtop_toNat_pos
            have htoNat_le : Ntop.toNat ≤ N1.toNat * K := by
              have hle := ENat.toNat_le_toNat hNtop_le
                (WithTop.mul_ne_top hN1_top (ENat.natCast_ne_top K))
              simpa only [ENat.toNat_mul, ENat.toNat_natCast] using hle
            have hK_real_le :
                (K : ℝ) ≤ ((d : ℝ) + 1) * Real.exp ((d : ℝ) * Real.binEntropy θ) *
                  (sNat : ℝ) ^ (θ * (d : ℝ)) := by
              have hsum_real :
                  (K : ℝ) = ∑ j ∈ Finset.range (Nat.floor (θ * (d : ℝ)) + 1),
                    (d.choose j : ℝ) * (sNat : ℝ) ^ j := by
                dsimp only [K]
                push_cast
                rfl
              rw [hsum_real]
              exact Metric.sum_choose_mul_pow_le_of_binEntropy hd_pos hθ0.le hθhalf hsNat_real_ge1
            have hlog_K :
                Real.log (K : ℝ) ≤
                  Real.log ((d : ℝ) + 1) + (d : ℝ) * Real.binEntropy θ +
                    (θ * (d : ℝ)) * Real.log (sNat : ℝ) := by
              calc
                Real.log (K : ℝ)
                  ≤ Real.log (((d : ℝ) + 1) * Real.exp ((d : ℝ) * Real.binEntropy θ) *
                      (sNat : ℝ) ^ (θ * (d : ℝ))) :=
                    Real.log_le_log hK_rpos hK_real_le
                _ = Real.log (((d : ℝ) + 1) * Real.exp ((d : ℝ) * Real.binEntropy θ)) +
                      Real.log ((sNat : ℝ) ^ (θ * (d : ℝ))) :=
                    Real.log_mul (by positivity) (by positivity)
                _ = Real.log ((d : ℝ) + 1) + Real.log (Real.exp ((d : ℝ) * Real.binEntropy θ)) +
                      (θ * (d : ℝ)) * Real.log (sNat : ℝ) := by
                    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
                      Real.log_rpow (by positivity)]
                _ = Real.log ((d : ℝ) + 1) + (d : ℝ) * Real.binEntropy θ +
                      (θ * (d : ℝ)) * Real.log (sNat : ℝ) := by
                    rw [Real.log_exp]
            have hlog_top_le :
                Real.log (Ntop.toNat : ℝ) / (d : ℝ) ≤
                  Real.log (N1.toNat : ℝ) / (d : ℝ) + cErr +
                    Real.log ((d : ℝ) + 1) / (d : ℝ) := by
              have hlog_prod :
                  Real.log (Ntop.toNat : ℝ) ≤
                    Real.log (N1.toNat : ℝ) + Real.log (K : ℝ) := by
                calc
                  Real.log (Ntop.toNat : ℝ)
                    ≤ Real.log ((N1.toNat : ℝ) * (K : ℝ)) :=
                      Real.log_le_log hNtop_toNat_rpos (by exact_mod_cast htoNat_le)
                  _ = Real.log (N1.toNat : ℝ) + Real.log (K : ℝ) :=
                      Real.log_mul hN1_toNat_rpos.ne' hK_rpos.ne'
              have hdiv := div_le_div_of_nonneg_right
                (hlog_prod.trans (add_le_add_right hlog_K _)) hd_rpos.le
              have hsimp :
                  (Real.log (N1.toNat : ℝ) +
                    (Real.log ((d : ℝ) + 1) + (d : ℝ) * Real.binEntropy θ +
                      (θ * (d : ℝ)) * Real.log (sNat : ℝ))) / (d : ℝ) =
                  Real.log (N1.toNat : ℝ) / (d : ℝ) + cErr +
                    Real.log ((d : ℝ) + 1) / (d : ℝ) := by
                dsimp only [cErr]
                field_simp
                ring
              exact hdiv.trans_eq hsimp
            rw [@logOpenSpanNumber_eq_coe_toNat (Fin d → X)
                  (Metric.lpAvgPseudoMetricSpace d ⊤ le_top) _ _ hNtop_ne0 hNtop_ne_top,
              @logOpenSpanNumber_eq_coe_toNat (Fin d → X)
                  (Metric.lpAvgPseudoMetricSpace d 1 le_rfl) _ _ hN1_ne0 hN1_top]
            change ((Real.log (Ntop.toNat : ℝ) : EReal) / ((d : ℕ) : EReal)) ≤
              ((Real.log (N1.toNat : ℝ) : EReal) / ((d : ℕ) : EReal)) + (cErr : EReal) +
                ((Real.log ((d : ℝ) + 1) / (d : ℝ) : ℝ) : EReal)
            rw [← EReal.coe_natCast, ← EReal.coe_div, ← EReal.coe_div]
            exact_mod_cast hlog_top_le
      have h1 := (soficScaleEntropy_le_limsup S m.toPseudoMetricSpace ⊤ le_top (2 * η) hF hδ).trans
        hlim_le
      have h2 : soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top (2 * η) + ((-cErr : ℝ) : EReal) ≤
          (Filter.limsup
            (fun i : ℕ ↦
              @logOpenSpanNumber (Fin (S.deg i) → X)
                (Metric.lpAvgPseudoMetricSpace (S.deg i) 1 le_rfl)
                ε (soficMicrostateSet m.toPseudoMetricSpace F δ (S.map i)) /
                ((S.deg i : ℕ) : EReal)) atTop + (cErr : EReal)) + ((-cErr : ℝ) : EReal) := by
        gcongr
      rwa [ereal_add_coe_sub_coe] at h2
    have hfinal :
        (soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top (2 * η) + ((-cErr : ℝ) : EReal)) +
          (cErr : EReal) ≤
        soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl ε + (cErr : EReal) := by
      gcongr
    have hcancel :
        (soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top (2 * η) + ((-cErr : ℝ) : EReal)) +
          (cErr : EReal) =
        soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top (2 * η) := by
      simpa only [neg_neg] using ereal_add_coe_sub_coe
        (soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top (2 * η)) (-cErr)
    rw [hcancel] at hfinal
    simpa only [cErr, EReal.coe_add, add_assoc] using hfinal
  · have hemptyX : IsEmpty X := not_nonempty_iff.mp hX
    rw [@soficScaleEntropy_eq_bot_of_isEmpty Γ _ X _ hemptyX]
    exact bot_le

end ScaleEntropyComparison

/-! ### Fixed-Metric Equivalence under Tame or Finite Growth (Propositions 3.5 & 3.8) -/

section EndpointComparison

private lemma eventually_soficScaleEntropy_top_eq_bot_of_one_eq_bot
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hbot : soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl ε₀ = ⊥) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top r = ⊥ := by
  have h1_sub : 0 < 1 - α := sub_pos.mpr hα1
  have htpow_tend : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero h1_sub
  have hhalf_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ (1 - α) ≤ 1 / 2 :=
    htpow_tend (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top (2 * ε ^ α) = ⊥ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hε₀), hhalf_ev] with ε hε hθhalf
    have hε_pos : 0 < ε := hε.1
    have hε_lt1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have h1_bot : soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl ε = ⊥ :=
      soficScaleEntropy_eq_bot_of_pos S m.toPseudoMetricSpace 1 le_rfl hε₀ hbot
    have h38 := soficScaleEntropy_top_le_one_add S m hm hα0 hα1 hε_pos hε_lt1 hθhalf
    rw [h1_bot, EReal.bot_add, EReal.bot_add] at h38
    exact le_bot_iff.mp h38
  have hmap : Filter.map (fun ε : ℝ ↦ 2 * ε ^ α) (𝓝[>] 0) = 𝓝[>] 0 := by
    let φ : ℝ → ℝ := fun ε ↦ 2 * ε ^ α
    let ψ : ℝ → ℝ := fun r ↦ (r / 2) ^ α⁻¹
    have hφ : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_mem_nhdsWithin.mono fun ε hε ↦
        mul_pos two_pos (Real.rpow_pos_of_pos hε α)⟩
      simpa [φ] using
        ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hα0).const_mul 2
    have hψ : Tendsto ψ (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_mem_nhdsWithin.mono fun r hr ↦
        Real.rpow_pos_of_pos (div_pos hr two_pos) α⁻¹⟩
      have hdiv : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).div_const 2
      exact hdiv.rpow_const_nhds_zero (inv_pos.2 hα0)
    have hφψ : (φ ∘ ψ) =ᶠ[𝓝[>] 0] id := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      change 2 * ((r / 2) ^ α⁻¹) ^ α = r
      rw [← Real.rpow_mul (div_pos hr two_pos).le, inv_mul_cancel₀ hα0.ne', Real.rpow_one,
        mul_div_cancel₀ _ two_ne_zero]
    refine le_antisymm hφ ?_
    calc
      𝓝[>] (0 : ℝ) = Filter.map id (𝓝[>] 0) := Filter.map_id.symm
      _ = Filter.map (φ ∘ ψ) (𝓝[>] 0) := Filter.map_congr hφψ.symm
      _ = Filter.map φ (Filter.map ψ (𝓝[>] 0)) := Filter.map_map.symm
      _ ≤ Filter.map φ (𝓝[>] 0) := Filter.map_mono hψ
  rw [← hmap, Filter.eventually_map]
  exact hev_eps

private lemma soficMetricMeanDim_top_le_inv_mul_one_of_tendsto
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hcov : Tendsto (fun ε : ℝ ↦
      ε ^ (1 - α) * Real.log
        ((@Metric.openSpanNumber X m.toPseudoMetricSpace (ε ^ α) Set.univ).toNat : ℝ))
      (𝓝[>] 0) (𝓝 0)) :
    lowerSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
      ((α⁻¹ : ℝ) : EReal) * lowerSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl ∧
    upperSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
      ((α⁻¹ : ℝ) : EReal) * upperSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl := by
  by_cases hex_bot : ∃ ε₀ > (0 : ℝ), soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl ε₀ = ⊥
  · obtain ⟨ε₀, hε₀, hbot⟩ := hex_bot
    have hev_1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl ε / (Real.log (1 / ε) : EReal) = ⊥ := by
      filter_upwards [Ioo_mem_nhdsGT hε₀,
        (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_gt_atTop 0] with
        ε _ hlog
      have h1_bot : soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl ε = ⊥ :=
        soficScaleEntropy_eq_bot_of_pos S m.toPseudoMetricSpace 1 le_rfl hε₀ hbot
      rw [h1_bot]
      have hlog' : 0 < Real.log (1 / ε) := by
        rw [one_div]
        exact hlog
      exact EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hlog') (EReal.coe_ne_top _)
    have hev_top_ent :=
      eventually_soficScaleEntropy_top_eq_bot_of_one_eq_bot S m hm hα0 hα1 hε₀ hbot
    have hev_top : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top r / (Real.log (1 / r) : EReal) = ⊥ := by
      filter_upwards [hev_top_ent,
        (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_gt_atTop 0] with
        r hr hlog
      rw [hr]
      have hlog' : 0 < Real.log (1 / r) := by
        rw [one_div]
        exact hlog
      exact EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hlog') (EReal.coe_ne_top _)
    have hL1_low : lowerSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl = ⊥ := by
      rw [lowerSoficMetricMeanDim_def, Filter.liminf_congr hev_1, Filter.liminf_const]
    have hL1_up : upperSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl = ⊥ := by
      rw [upperSoficMetricMeanDim_def, Filter.limsup_congr hev_1, Filter.limsup_const]
    have hLt_low : lowerSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top = ⊥ := by
      rw [lowerSoficMetricMeanDim_def, Filter.liminf_congr hev_top, Filter.liminf_const]
    have hLt_up : upperSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top = ⊥ := by
      rw [upperSoficMetricMeanDim_def, Filter.limsup_congr hev_top, Filter.limsup_const]
    rw [hL1_low, hL1_up, hLt_low, hLt_up, EReal.coe_mul_bot_of_pos (inv_pos.mpr hα0)]
    exact ⟨le_rfl, le_rfl⟩
  · push Not at hex_bot
    have h1_nonneg : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl r := fun r hr ↦
      zero_le_soficScaleEntropy_of_ne_bot S m.toPseudoMetricSpace 1 le_rfl hr.1 (hex_bot r hr.1)
    have htop_nonneg : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top r := fun r hr ↦
      (h1_nonneg r hr).trans (soficScaleEntropy_le_of_le S m.toPseudoMetricSpace le_rfl le_top r)
    let e : ℝ → ℝ := fun ε ↦
      Real.binEntropy (ε ^ (1 - α)) +
        ε ^ (1 - α) * Real.log
          ((@Metric.openSpanNumber X m.toPseudoMetricSpace (ε ^ α) Set.univ).toNat : ℝ)
    have he_tend : Tendsto e (𝓝[>] 0) (𝓝 0) := by
      have h1_sub : 0 < 1 - α := sub_pos.mpr hα1
      have htpow_tend : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero h1_sub
      have hbin_tend : Tendsto (fun ε : ℝ ↦ Real.binEntropy (ε ^ (1 - α))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, Real.binEntropy_zero] using
          Real.binEntropy_continuous.continuousAt.tendsto.comp htpow_tend
      simpa only [e, add_zero] using hbin_tend.add hcov
    have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        soficScaleEntropy S m.toPseudoMetricSpace ⊤ le_top (2 * ε ^ α) ≤
          soficScaleEntropy S m.toPseudoMetricSpace 1 le_rfl ε + (e ε : EReal) := by
      have h1_sub : 0 < 1 - α := sub_pos.mpr hα1
      have htpow_tend : Tendsto (fun ε : ℝ ↦ ε ^ (1 - α)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero h1_sub
      have hhalf_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ (1 - α) ≤ 1 / 2 :=
        htpow_tend (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hhalf_ev] with ε hε hθhalf
      simpa only [e, EReal.coe_add, add_assoc] using
        soficScaleEntropy_top_le_one_add S m hm hα0 hα1 hε.1 hε.2 hθhalf
    rw [lowerSoficMetricMeanDim_def, lowerSoficMetricMeanDim_def,
      upperSoficMetricMeanDim_def, upperSoficMetricMeanDim_def]
    exact ⟨liminf_div_log_inv_le_of_eventually_le zero_lt_one two_pos hα0
        htop_nonneg h1_nonneg he_tend hle_ev,
      limsup_div_log_inv_le_of_eventually_le zero_lt_one two_pos hα0
        htop_nonneg h1_nonneg he_tend hle_ev⟩

private lemma le_of_forall_Ioo_inv_mul_le {L_top L_1 : EReal}
    (h : ∀ α ∈ Set.Ioo (0 : ℝ) 1, L_top ≤ ((α⁻¹ : ℝ) : EReal) * L_1) :
    L_top ≤ L_1 := by
  induction hL1 : L_1 using EReal.rec with
  | bot =>
    have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hL1, EReal.coe_mul_bot_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)⁻¹)] at hhalf
    exact hhalf
  | top => exact le_top
  | coe x =>
    have hnb : NeBot (𝓝[<] (1 : ℝ)) := nhdsLT_neBot 1
    have htend : Tendsto (fun α : ℝ ↦ (((α⁻¹ * x : ℝ)) : EReal)) (𝓝[<] 1) (𝓝 (x : EReal)) := by
      have hreal : Tendsto (fun α : ℝ ↦ α⁻¹ * x) (𝓝[<] 1) (𝓝 x) := by
        simpa only [inv_one, one_mul] using
          ((continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds).mul_const x
      simpa only [Function.comp_def] using
        continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
    have hα_le := h α hα
    rwa [hL1, ← EReal.coe_mul] at hα_le

private lemma le_of_forall_gt_one_add_mul_le {L_top L_1 : EReal} {β : ℝ} (hβ0 : 0 ≤ β)
    (h : ∀ a : ℝ, β < a → L_top ≤ ((1 + a : ℝ) : EReal) * L_1) :
    L_top ≤ ((1 : EReal) + (β : EReal)) * L_1 := by
  have h1β_pos : 0 < 1 + β := by linarith
  induction hL1 : L_1 using EReal.rec with
  | bot =>
    have hstep := h (β + 1) (by linarith)
    rw [hL1, EReal.coe_mul_bot_of_pos (by linarith : 0 < 1 + (β + 1))] at hstep
    rw [← EReal.coe_one, ← EReal.coe_add, EReal.coe_mul_bot_of_pos h1β_pos]
    exact hstep
  | top =>
    rw [← EReal.coe_one, ← EReal.coe_add, EReal.coe_mul_top_of_pos h1β_pos]
    exact le_top
  | coe x =>
    have hnb : NeBot (𝓝[>] β) := nhdsGT_neBot β
    have htend : Tendsto (fun a : ℝ ↦ (((1 + a) * x : ℝ) : EReal)) (𝓝[>] β)
        (𝓝 (((1 + β) * x : ℝ) : EReal)) := by
      have hreal : Tendsto (fun a : ℝ ↦ (1 + a) * x) (𝓝[>] β) (𝓝 ((1 + β) * x)) :=
        ((tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const x)
      simpa only [Function.comp_def] using
        continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
    rw [← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_mul]
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : β < a)
    have ha_le := h a ha
    rwa [hL1, ← EReal.coe_mul] at ha_le

/-- **Proposition 3.5 (Lower fixed-metric equality under tame growth)**: for any compatible
metric `m` on a compact space `X` with tame growth of covering numbers, the lower sofic
$p$-metric mean dimensions coincide for all $1 \le p \le \infty$. -/
theorem lowerSoficMetricMeanDim_eq_of_hasTameCoveringGrowth
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    (htame : @Metric.HasTameCoveringGrowth X m.toPseudoMetricSpace)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    lowerSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl =
      lowerSoficMetricMeanDim S m.toPseudoMetricSpace p hp ∧
    lowerSoficMetricMeanDim S m.toPseudoMetricSpace p hp =
      lowerSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top := by
  have h1p := lowerSoficMetricMeanDim_le_of_le S m.toPseudoMetricSpace le_rfl hp
  have hp_top := lowerSoficMetricMeanDim_le_of_le S m.toPseudoMetricSpace hp le_top
  have htop_1 :
      lowerSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
        lowerSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl := by
    refine le_of_forall_Ioo_inv_mul_le fun α hα ↦ ?_
    have hα0 : 0 < α := hα.1
    have hα1 : α < 1 := hα.2
    have hcov : Tendsto (fun ε : ℝ ↦
        ε ^ (1 - α) * Real.log
          ((@Metric.openSpanNumber X m.toPseudoMetricSpace (ε ^ α) Set.univ).toNat : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      have hexp_pos : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα1) hα0
      have hpow_map : Tendsto (fun ε : ℝ ↦ ε ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hα0,
          eventually_mem_nhdsWithin.mono fun ε hε ↦ Real.rpow_pos_of_pos hε α⟩
      refine (htame.tendsto hexp_pos |>.comp hpow_map).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul hε.le, mul_div_cancel₀ _ hα0.ne']
    exact (soficMetricMeanDim_top_le_inv_mul_one_of_tendsto S m hm hα0 hα1 hcov).1
  exact ⟨le_antisymm h1p (hp_top.trans htop_1), le_antisymm hp_top (htop_1.trans h1p)⟩

/-- **Proposition 3.5 (Upper fixed-metric equality under tame growth)**: for any compatible
metric `m` on a compact space `X` with tame growth of covering numbers, the upper sofic
$p$-metric mean dimensions coincide for all $1 \le p \le \infty$. -/
theorem upperSoficMetricMeanDim_eq_of_hasTameCoveringGrowth
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    (htame : @Metric.HasTameCoveringGrowth X m.toPseudoMetricSpace)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    upperSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl =
      upperSoficMetricMeanDim S m.toPseudoMetricSpace p hp ∧
    upperSoficMetricMeanDim S m.toPseudoMetricSpace p hp =
      upperSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top := by
  have h1p := upperSoficMetricMeanDim_le_of_le S m.toPseudoMetricSpace le_rfl hp
  have hp_top := upperSoficMetricMeanDim_le_of_le S m.toPseudoMetricSpace hp le_top
  have htop_1 :
      upperSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
        upperSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl := by
    refine le_of_forall_Ioo_inv_mul_le fun α hα ↦ ?_
    have hα0 : 0 < α := hα.1
    have hα1 : α < 1 := hα.2
    have hcov : Tendsto (fun ε : ℝ ↦
        ε ^ (1 - α) * Real.log
          ((@Metric.openSpanNumber X m.toPseudoMetricSpace (ε ^ α) Set.univ).toNat : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      have hexp_pos : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα1) hα0
      have hpow_map : Tendsto (fun ε : ℝ ↦ ε ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hα0,
          eventually_mem_nhdsWithin.mono fun ε hε ↦ Real.rpow_pos_of_pos hε α⟩
      refine (htame.tendsto hexp_pos |>.comp hpow_map).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul hε.le, mul_div_cancel₀ _ hα0.ne']
    exact (soficMetricMeanDim_top_le_inv_mul_one_of_tendsto S m hm hα0 hα1 hcov).2
  exact ⟨le_antisymm h1p (hp_top.trans htop_1), le_antisymm hp_top (htop_1.trans h1p)⟩

private lemma soficMetricMeanDim_top_le_one_add_beta_mul_one
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    (hβ : @Metric.coveringGrowthExponent X m.toPseudoMetricSpace < ⊤) :
    lowerSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
      ((1 : EReal) + ((@Metric.coveringGrowthExponent X m.toPseudoMetricSpace).toReal : EReal)) *
        lowerSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl ∧
    upperSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
      ((1 : EReal) + ((@Metric.coveringGrowthExponent X m.toPseudoMetricSpace).toReal : EReal)) *
        upperSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl := by
  let β : ℝ := (@Metric.coveringGrowthExponent X m.toPseudoMetricSpace).toReal
  have hβ_eq : ENNReal.ofReal β = @Metric.coveringGrowthExponent X m.toPseudoMetricSpace :=
    ENNReal.ofReal_toReal hβ.ne
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  have hstep : ∀ a : ℝ, β < a →
      lowerSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
        ((1 + a : ℝ) : EReal) * lowerSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl ∧
      upperSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
        ((1 + a : ℝ) : EReal) * upperSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl := by
    intro a ha
    have ha_pos : 0 < a := lt_of_le_of_lt hβ0 ha
    have hlt_exp : @Metric.coveringGrowthExponent X m.toPseudoMetricSpace < ENNReal.ofReal a := by
      rw [← hβ_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr ha
    have hlim_a := (@Metric.tendsto_rpow_mul_log_openSpanNumber_of_gt_coveringGrowthExponent
      X m.toPseudoMetricSpace a hlt_exp).2.2.2
    let α : ℝ := 1 / (1 + a)
    have h1a_pos : 0 < 1 + a := by linarith
    have hα0 : 0 < α := div_pos zero_lt_one h1a_pos
    have hα1 : α < 1 := (div_lt_one h1a_pos).mpr (by linarith)
    have hα_inv : α⁻¹ = 1 + a := by
      dsimp only [α]
      rw [one_div, inv_inv]
    have hα_mul_a : α * a = 1 - α := by
      dsimp only [α]
      field_simp
      ring
    have hpow_map : Tendsto (fun ε : ℝ ↦ ε ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hα0,
        eventually_mem_nhdsWithin.mono fun ε hε ↦ Real.rpow_pos_of_pos hε α⟩
    have hcov : Tendsto (fun ε : ℝ ↦
        ε ^ (1 - α) * Real.log
          ((@Metric.openSpanNumber X m.toPseudoMetricSpace (ε ^ α) Set.univ).toNat : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      refine (hlim_a.comp hpow_map).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul hε.le, hα_mul_a]
    have hres := soficMetricMeanDim_top_le_inv_mul_one_of_tendsto S m hm hα0 hα1 hcov
    rw [hα_inv] at hres
    exact hres
  exact ⟨le_of_forall_gt_one_add_mul_le hβ0 fun a ha ↦ (hstep a ha).1,
    le_of_forall_gt_one_add_mul_le hβ0 fun a ha ↦ (hstep a ha).2⟩

/-- **Proposition 3.8 (Quantitative comparison for lower sofic $p$-metric mean dimension)**:
for any compatible metric `m` on a compact space `X` with finite covering-growth exponent
$\beta(X, \rho) < \infty$ and every $1 \le p \le \infty$,
$$\underline{\mathrm{mdim}}_{\Sigma, 1}(X, \rho) \le \underline{\mathrm{mdim}}_{\Sigma, p}(X,
\rho) \le \underline{\mathrm{mdim}}_{\Sigma, \infty}(X, \rho) \le (1 + \beta(X, \rho))
\underline{\mathrm{mdim}}_{\Sigma, 1}(X, \rho).$$ -/
theorem lowerSoficMetricMeanDim_quantitative_comparison
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    (hβ : @Metric.coveringGrowthExponent X m.toPseudoMetricSpace < ⊤)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    lowerSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl ≤
      lowerSoficMetricMeanDim S m.toPseudoMetricSpace p hp ∧
    lowerSoficMetricMeanDim S m.toPseudoMetricSpace p hp ≤
      lowerSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ∧
    lowerSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
      ((1 : EReal) + ((@Metric.coveringGrowthExponent X m.toPseudoMetricSpace).toReal : EReal)) *
        lowerSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl :=
  ⟨lowerSoficMetricMeanDim_le_of_le S m.toPseudoMetricSpace le_rfl hp,
    lowerSoficMetricMeanDim_le_of_le S m.toPseudoMetricSpace hp le_top,
    (soficMetricMeanDim_top_le_one_add_beta_mul_one S m hm hβ).1⟩

/-- **Proposition 3.8 (Quantitative comparison for upper sofic $p$-metric mean dimension)**:
for any compatible metric `m` on a compact space `X` with finite covering-growth exponent
$\beta(X, \rho) < \infty$ and every $1 \le p \le \infty$,
$$\overline{\mathrm{mdim}}_{\Sigma, 1}(X, \rho) \le \overline{\mathrm{mdim}}_{\Sigma, p}(X,
\rho) \le \overline{\mathrm{mdim}}_{\Sigma, \infty}(X, \rho) \le (1 + \beta(X, \rho))
\overline{\mathrm{mdim}}_{\Sigma, 1}(X, \rho).$$ -/
theorem upperSoficMetricMeanDim_quantitative_comparison
    {Γ : Type*} [Group Γ] {X : Type*} [TopologicalSpace X] [CompactSpace X] [MulAction Γ X]
    (S : Group.SoficApproxSeq Γ) (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    (hβ : @Metric.coveringGrowthExponent X m.toPseudoMetricSpace < ⊤)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    upperSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl ≤
      upperSoficMetricMeanDim S m.toPseudoMetricSpace p hp ∧
    upperSoficMetricMeanDim S m.toPseudoMetricSpace p hp ≤
      upperSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ∧
    upperSoficMetricMeanDim S m.toPseudoMetricSpace ⊤ le_top ≤
      ((1 : EReal) + ((@Metric.coveringGrowthExponent X m.toPseudoMetricSpace).toReal : EReal)) *
        upperSoficMetricMeanDim S m.toPseudoMetricSpace 1 le_rfl :=
  ⟨upperSoficMetricMeanDim_le_of_le S m.toPseudoMetricSpace le_rfl hp,
    upperSoficMetricMeanDim_le_of_le S m.toPseudoMetricSpace hp le_top,
    (soficMetricMeanDim_top_le_one_add_beta_mul_one S m hm hβ).2⟩

end EndpointComparison

/-! ### Prescribed Covering-Growth Exponent on the Cantor Cube (Example 3.9) -/

section CantorExample

/-- **Example 3.9 (Quantitative comparison on the Cantor cube with prescribed exponent $b > 0$)**:
equipping $\mathbb{N} \to \mathrm{Bool}$ with the compatible ultrametric $\rho_b$
(`Metric.cantorGrowthMetricSpace b hb`) of covering-growth exponent $b > 0$, both the lower and
upper sofic $p$-metric mean dimensions satisfy the quantitative comparison with endpoint factor
$1 + b$. -/
theorem cantor_prescribed_beta_quantitative_comparison
    {Γ : Type*} [Group Γ] [MulAction Γ (ℕ → Bool)]
    (S : Group.SoficApproxSeq Γ) {b : ℝ} (hb : 0 < b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (lowerSoficMetricMeanDim S (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace 1 le_rfl ≤
        lowerSoficMetricMeanDim S
          (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace p hp ∧
      lowerSoficMetricMeanDim S (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace p hp ≤
        lowerSoficMetricMeanDim S
          (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace ⊤ le_top ∧
      lowerSoficMetricMeanDim S
          (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace ⊤ le_top ≤
        ((1 : EReal) + (b : EReal)) *
          lowerSoficMetricMeanDim S
            (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace 1 le_rfl) ∧
    (upperSoficMetricMeanDim S (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace 1 le_rfl ≤
        upperSoficMetricMeanDim S
          (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace p hp ∧
      upperSoficMetricMeanDim S (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace p hp ≤
        upperSoficMetricMeanDim S
          (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace ⊤ le_top ∧
      upperSoficMetricMeanDim S
          (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace ⊤ le_top ≤
        ((1 : EReal) + (b : EReal)) *
          upperSoficMetricMeanDim S
            (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace 1 le_rfl) := by
  have hβ :
      @Metric.coveringGrowthExponent (ℕ → Bool)
        (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace < ⊤ := by
    rw [Metric.coveringGrowthExponent_cantorGrowthMetricSpace b hb]
    exact ENNReal.ofReal_lt_top
  have hβ_toReal :
      (@Metric.coveringGrowthExponent (ℕ → Bool)
        (Metric.cantorGrowthMetricSpace b hb).toPseudoMetricSpace).toReal = b := by
    rw [Metric.coveringGrowthExponent_cantorGrowthMetricSpace b hb, ENNReal.toReal_ofReal hb.le]
  have hlow :=
    lowerSoficMetricMeanDim_quantitative_comparison S (Metric.cantorGrowthMetricSpace b hb)
      (Metric.cantorGrowthMetricSpace_topology_eq b hb) hβ hp
  have hup :=
    upperSoficMetricMeanDim_quantitative_comparison S (Metric.cantorGrowthMetricSpace b hb)
      (Metric.cantorGrowthMetricSpace_topology_eq b hb) hβ hp
  rw [hβ_toReal] at hlow hup
  exact ⟨hlow, hup⟩

end CantorExample

end Papers.arxiv_2607_21376

end
