module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18756.ValueAsymptoticsCEBasic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.ReversedWeibull
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2602_18756.ValueAsymptoticsDPBasic

/-!
# Certainty-Equivalent Value Asymptotics Across All Extreme-Value Regimes

Certainty-equivalent (CE) value asymptotics in the Fréchet (`γ ∈ (0, 1)`), reversed Weibull
(`γ ∈ (-1, 0)` second-order and `γ < 0` first-order), and Gumbel (`γ = 0`) extreme-value domains
of attraction without assuming CDF continuity, together with the `uniformMeasure 0 1` (`γ = -1`)
counterexample to the unguarded Weibull CE second-order proposition `prop:ce-value-gamma-le-0`
for `arXiv:2602.18756`.

## Main declarations

- `Papers.arxiv_2602_18756.tendsto_ceValue_div_evtQuantile_frechet`: Fréchet CE value
  asymptotics (`prop:ce-value-gamma-ge-0`).
- `Papers.arxiv_2602_18756.tendsto_ceValue_sub_div_weibull`,
  `Papers.arxiv_2602_18756.tendsto_ceValue_weibull`: repaired Weibull CE second-order
  asymptotics (`γ ∈ (-1, 0)`) and first-order endpoint convergence (all `γ < 0`).
- `Papers.arxiv_2602_18756.ceValue_gamma_le_neg_one_counterexample`: `uniformMeasure 0 1`
  counterexample (`γ = -1`) refuting literal `prop:ce-value-gamma-le-0` for `γ ≤ -1`.
- `Papers.arxiv_2602_18756.tendsto_ceValue_gumbel_second_order`,
  `Papers.arxiv_2602_18756.tendsto_ceValue_div_gumbel`: Gumbel CE second-order and
  first-order asymptotics (`prop:ce-value-gamma-eq-0`).
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped Asymptotics

private theorem tendsto_nat_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using hinv.add_const (1 : ℝ)
  have h1 := h2.inv₀ one_ne_zero
  rw [inv_one] at h1
  refine h1.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hn0]
  ring

private theorem tendsto_nat_mul_of_succ {p : ℕ → ℝ} {L : ℝ}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * p (n + 1)) atTop (𝓝 L) := by
  have hp_succ : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * p (n + 1)) atTop (𝓝 L) :=
    hp.comp (tendsto_add_atTop_nat 1)
  have h1 := tendsto_nat_div_succ.mul hp_succ
  rw [one_mul] at h1
  exact h1.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n _ ↦ by
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn1])

/-! ### 1. Fréchet CE Value Asymptotics (`0 < γ < 1`) -/

private theorem tendsto_ceValue_div_smooth_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ evtQuantile μ n) ~[atTop] v)
    (hv_diff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 γ)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ ceValue μ n k / v n) atTop (𝓝 (ceSeq γ k))
  | 0 => by simp
  | k + 1 => by
      have hint := integrable_id_of_frechet_lt_one μ h0 hγ0 hγ1 hdoa
      have ih :=
        tendsto_ceValue_div_smooth_frechet μ h0 hγ0 hγ1 hdoa hv_pos hv_eq hv_diff k
      let e : ℕ → ℝ := fun n ↦ ceValue μ n (k + 1) / v n
      let ek : ℕ → ℝ := fun n ↦ ceValue μ n k / v n
      let q : ℕ → ℝ := fun n ↦ ceThreshold μ (n + 1) (k + 1)
      let p : ℕ → ℝ := fun n ↦ μ.real (Set.Ici (q n))
      let tailI : ℕ → ℝ := fun n ↦ ∫ u in Set.Ioi (q n), survivalFun μ u
      let α : ℕ → ℝ := fun n ↦ (1 - p n) * (v n / v (n + 1)) - 1
      let β : ℕ → ℝ := fun n ↦
        p n * (v n / v (n + 1)) * ek n + p n * (q n / v (n + 1)) + tailI n / v (n + 1)
      have hrec : ∀ᶠ n in atTop, e (n + 1) = (1 + α n) * e n + β n := by
        filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos] with n hvn hvn1
        dsimp [e, ek, α, β, q, p, tailI]
        rw [ceValue_rec_exact μ hint n k]
        field_simp [hvn.ne', hvn1.ne']
        ring
      obtain ⟨hv_rat, hv_lin⟩ := tendsto_smooth_div_succ_and_diff hv_pos hv_diff
      have hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 ((k + 1 : ℕ) : ℝ)) :=
        tendsto_nat_mul_of_succ
          (tendsto_mul_probs_ceThreshold_frechet μ hγ0 hdoa (Nat.succ_pos k)).2
      let c : ℝ := ((k + 1 : ℕ) : ℝ) + γ
      have hc : 0 < c := by positivity
      have hα : Tendsto (fun n : ℕ ↦ (n : ℝ) * α n) atTop (𝓝 (-c)) := by
        have h1 := hv_lin.sub (hnp.mul hv_rat)
        rw [mul_one, show -γ - ((k + 1 : ℕ) : ℝ) = -c by dsimp [c]; ring] at h1
        exact h1.congr fun n ↦ by dsimp [α]; ring
      have hq_succ : Tendsto (fun n : ℕ ↦ q n / v (n + 1)) atTop
          (𝓝 (((k + 1 : ℕ) : ℝ) ^ (-γ))) := by
        have hq_rat := tendsto_ceThreshold_div_evtQuantile_frechet μ hγ0 hdoa (Nat.succ_pos k)
        have hq_ne : ∀ᶠ n : ℕ in atTop, evtQuantile μ n ≠ 0 :=
          ((tendsto_evtQuantile_atTop_of_frechet μ hγ0 hdoa).comp
            tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (0 : ℝ)) |>.mono
            fun _ h ↦ h.ne'
        have hUv : Tendsto (fun n : ℕ ↦ evtQuantile μ n / v n) atTop (𝓝 1) :=
          (Asymptotics.isEquivalent_iff_tendsto_one (hv_pos.mono fun _ h ↦ h.ne')).mp hv_eq
        have hqv : Tendsto (fun n : ℕ ↦ ceThreshold μ n (k + 1) / v n) atTop
            (𝓝 (((k + 1 : ℕ) : ℝ) ^ (-γ))) := by
          have hm := hq_rat.mul hUv
          rw [mul_one] at hm
          exact hm.congr' ((hq_ne.and hv_pos).mono fun n ⟨hUn, _⟩ ↦ by field_simp [hUn])
        exact (hqv.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
      have hI_succ : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / v (n + 1)) * tailI n)
          atTop (𝓝 ((γ / (1 - γ)) * ((k + 1 : ℕ) : ℝ) ^ (1 - γ))) :=
        ((tendsto_ceThreshold_tailIntegral_frechet μ hγ0 hγ1 hdoa hv_pos hv_eq
          (Nat.succ_pos k)).comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
      have hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 (c * ceSeq γ (k + 1))) := by
        have ht1 := ((hnp.mul hv_rat).mul ih).congr fun n ↦ rfl
        have ht2 := (hnp.mul hq_succ).congr fun n ↦ rfl
        have ht3 : Tendsto (fun n : ℕ ↦ (n : ℝ) / v (n + 1) * tailI n) atTop
            (𝓝 (1 * ((γ / (1 - γ)) * ((k + 1 : ℕ) : ℝ) ^ (1 - γ)))) := by
          refine (tendsto_nat_div_succ.mul hI_succ).congr'
            (((tendsto_add_atTop_nat 1).eventually hv_pos).mono fun n _ ↦ ?_)
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp only
          field_simp [hn1]
        have hsum := (ht1.add ht2).add ht3
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
        have hc0' : (k : ℝ) + 1 + γ ≠ 0 := by positivity
        have hpow : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-γ) =
            ((k + 1 : ℕ) : ℝ) ^ (1 - γ) := by
          rw [← Real.rpow_one_add' hk_pos.le (by linarith : 1 + -γ ≠ 0), sub_eq_add_neg]
        have hlim_eq : ((k + 1 : ℕ) : ℝ) * 1 * ceSeq γ k +
            ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-γ) +
            1 * ((γ / (1 - γ)) * ((k + 1 : ℕ) : ℝ) ^ (1 - γ)) = c * ceSeq γ (k + 1) := by
          rw [hpow, ceSeq_succ]
          dsimp [c]
          push_cast
          field_simp [hc0', h1γ]
          ring
        rw [hlim_eq] at hsum
        refine hsum.congr' (hv_pos.mono fun n _ ↦ ?_)
        dsimp [β, ek]
        ring
      exact tendsto_of_linear_sa hc hrec hα hβ

theorem tendsto_ceValue_div_evtQuantile_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ceValue μ n k / evtQuantile μ n) atTop (𝓝 (ceSeq γ k)) := by
  cases k with
  | zero => exact absurd hk (by omega)
  | succ k =>
      obtain ⟨v, hv_pos, hv_eq, hv_diff⟩ := exists_smooth_equiv_evtQuantile_frechet μ hγ0 hdoa
      have h1 := tendsto_ceValue_div_smooth_frechet μ h0 hγ0 hγ1 hdoa hv_pos hv_eq hv_diff (k + 1)
      have hq_ne : ∀ᶠ n : ℕ in atTop, evtQuantile μ n ≠ 0 :=
        ((tendsto_evtQuantile_atTop_of_frechet μ hγ0 hdoa).comp
          tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (0 : ℝ)) |>.mono
          fun _ h ↦ h.ne'
      have hrat : Tendsto (fun n : ℕ ↦ v n / evtQuantile μ n) atTop (𝓝 1) :=
        (Asymptotics.isEquivalent_iff_tendsto_one hq_ne).mp hv_eq.symm
      have hmul := h1.mul hrat
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [hv_pos, hq_ne] with n hvn hqn
      field_simp [hvn.ne', hqn]

/-! ### 2. Reversed Weibull CE Value Asymptotics and `γ = -1` Counterexample -/

private theorem tendsto_ceValue_sub_div_smooth_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal))
    {v : ℕ → ℝ} (hv_pos : ∀ᶠ n in atTop, 0 < v n)
    (hv_eq : (fun n : ℕ ↦ xStar - evtQuantile μ n) ~[atTop] v)
    (hv_diff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 γ)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ ((k : ℝ) * xStar - ceValue μ n k) / v n)
      atTop (𝓝 (ceSeq γ k))
  | 0 => by simp
  | k + 1 => by
      have hint := integrable_id_of_weibull μ h0 hγ_hi hdoa
      have ih := tendsto_ceValue_sub_div_smooth_weibull μ h0 hγ_lo hγ_hi hdoa hxStar
        hv_pos hv_eq hv_diff k
      let e : ℕ → ℝ := fun n ↦ (((k + 1 : ℕ) : ℝ) * xStar - ceValue μ n (k + 1)) / v n
      let ek : ℕ → ℝ := fun n ↦ ((k : ℝ) * xStar - ceValue μ n k) / v n
      let q : ℕ → ℝ := fun n ↦ ceThreshold μ (n + 1) (k + 1)
      let p : ℕ → ℝ := fun n ↦ μ.real (Set.Ici (q n))
      let tailI : ℕ → ℝ := fun n ↦ ∫ u in Set.Ioi (q n), survivalFun μ u
      let α : ℕ → ℝ := fun n ↦ (1 - p n) * (v n / v (n + 1)) - 1
      let β : ℕ → ℝ := fun n ↦
        p n * (v n / v (n + 1)) * ek n + p n * ((xStar - q n) / v (n + 1)) -
          tailI n / v (n + 1)
      have hrec : ∀ᶠ n in atTop, e (n + 1) = (1 + α n) * e n + β n := by
        filter_upwards [hv_pos, (tendsto_add_atTop_nat 1).eventually hv_pos] with n hvn hvn1
        dsimp [e, ek, α, β, q, p, tailI]
        rw [ceValue_deficiency_rec_exact μ hint xStar n k]
        field_simp [hvn.ne', hvn1.ne']
        ring
      obtain ⟨hv_rat, hv_lin⟩ := tendsto_smooth_div_succ_and_diff hv_pos hv_diff
      have hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 ((k + 1 : ℕ) : ℝ)) :=
        tendsto_nat_mul_of_succ
          (tendsto_mul_probs_ceThreshold_weibull μ hγ_hi hdoa hxStar (Nat.succ_pos k)).2
      let c : ℝ := ((k + 1 : ℕ) : ℝ) + γ
      have hc : 0 < c := by dsimp [c]; push_cast; linarith
      have hα : Tendsto (fun n : ℕ ↦ (n : ℝ) * α n) atTop (𝓝 (-c)) := by
        have h1 := hv_lin.sub (hnp.mul hv_rat)
        rw [mul_one, show -γ - ((k + 1 : ℕ) : ℝ) = -c by dsimp [c]; ring] at h1
        exact h1.congr fun n ↦ by dsimp [α]; ring
      have hgap_succ : Tendsto (fun n : ℕ ↦ (xStar - q n) / v (n + 1)) atTop
          (𝓝 (((k + 1 : ℕ) : ℝ) ^ (-γ))) := by
        have hrat := tendsto_gap_ceThreshold_div_weibull μ hγ_hi hdoa hxStar (Nat.succ_pos k)
        have hgn_ne : ∀ᶠ n : ℕ in atTop, xStar - evtQuantile μ n ≠ 0 :=
          (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ (sub_pos.mpr
            (evtQuantile_lt_rightEndpoint_of_weibull μ hγ_hi hdoa hxStar
              (one_lt_two.trans_le (Nat.cast_le.mpr hn)))).ne'
        have hUv : Tendsto (fun n : ℕ ↦ (xStar - evtQuantile μ n) / v n) atTop (𝓝 1) :=
          (Asymptotics.isEquivalent_iff_tendsto_one (hv_pos.mono fun _ h ↦ h.ne')).mp hv_eq
        have hqv : Tendsto (fun n : ℕ ↦ (xStar - ceThreshold μ n (k + 1)) / v n) atTop
            (𝓝 (((k + 1 : ℕ) : ℝ) ^ (-γ))) := by
          have hm := hrat.mul hUv
          rw [mul_one] at hm
          exact hm.congr' (hgn_ne.mono fun n hgn ↦ by field_simp [hgn])
        exact (hqv.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
      have hI_succ : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / v (n + 1)) * tailI n)
          atTop (𝓝 ((-γ / (1 - γ)) * ((k + 1 : ℕ) : ℝ) ^ (1 - γ))) :=
        ((tendsto_ceThreshold_tailIntegral_weibull μ hγ_hi hdoa hxStar hv_pos hv_eq
          (Nat.succ_pos k)).comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
      have hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop (𝓝 (c * ceSeq γ (k + 1))) := by
        have ht1 := ((hnp.mul hv_rat).mul ih).congr fun n ↦ rfl
        have ht2 := (hnp.mul hgap_succ).congr fun n ↦ rfl
        have ht3 : Tendsto (fun n : ℕ ↦ (n : ℝ) / v (n + 1) * tailI n) atTop
            (𝓝 (1 * ((-γ / (1 - γ)) * ((k + 1 : ℕ) : ℝ) ^ (1 - γ)))) := by
          refine (tendsto_nat_div_succ.mul hI_succ).congr'
            (((tendsto_add_atTop_nat 1).eventually hv_pos).mono fun n _ ↦ ?_)
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp only
          field_simp [hn1]
        have hsum := (ht1.add ht2).sub ht3
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h1γ : 1 - γ ≠ 0 := by linarith
        have hc0' : (k : ℝ) + 1 + γ ≠ 0 := by dsimp [c] at hc; push_cast at hc; linarith
        have hpow : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-γ) =
            ((k + 1 : ℕ) : ℝ) ^ (1 - γ) := by
          rw [← Real.rpow_one_add' hk_pos.le (by linarith : 1 + -γ ≠ 0), sub_eq_add_neg]
        have hlim_eq : ((k + 1 : ℕ) : ℝ) * 1 * ceSeq γ k +
            ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-γ) -
            1 * ((-γ / (1 - γ)) * ((k + 1 : ℕ) : ℝ) ^ (1 - γ)) = c * ceSeq γ (k + 1) := by
          rw [hpow, ceSeq_succ]
          dsimp [c]
          push_cast
          field_simp [hc0', h1γ]
          ring
        rw [hlim_eq] at hsum
        refine hsum.congr' (hv_pos.mono fun n _ ↦ ?_)
        dsimp [β, ek]
        ring
      exact tendsto_of_linear_sa hc hrec hα hβ

theorem tendsto_ceValue_sub_div_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ_lo : -1 < γ) (hγ_hi : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((k : ℝ) * xStar - ceValue μ n k) / (xStar - evtQuantile μ n))
      atTop (𝓝 (ceSeq γ k)) := by
  cases k with
  | zero => exact absurd hk (by omega)
  | succ k =>
      obtain ⟨v, hv_pos, hv_eq, hv_diff⟩ := exists_smooth_equiv_gap_weibull μ hγ_hi hdoa hxStar
      have h1 := tendsto_ceValue_sub_div_smooth_weibull μ h0 hγ_lo hγ_hi hdoa hxStar
        hv_pos hv_eq hv_diff (k + 1)
      have hgap_pos : ∀ᶠ n : ℕ in atTop, 0 < xStar - evtQuantile μ n :=
        (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦
          sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ_hi hdoa hxStar
            (one_lt_two.trans_le (Nat.cast_le.mpr hn)))
      have hrat : Tendsto (fun n : ℕ ↦ v n / (xStar - evtQuantile μ n)) atTop (𝓝 1) :=
        (Asymptotics.isEquivalent_iff_tendsto_one (hgap_pos.mono fun _ h ↦ h.ne')).mp hv_eq.symm
      have hmul := h1.mul hrat
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [hv_pos, hgap_pos] with n hvn hgn
      field_simp [hvn.ne', hgn.ne']

private theorem tendsto_ceValue_deficiency_zero_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (k : ℝ) * xStar - ceValue μ n k) atTop (𝓝 0)
  | 0 => by simp
  | k + 1 => by
      have hint := integrable_id_of_weibull μ h0 hγ hdoa
      have ih := tendsto_ceValue_deficiency_zero_weibull μ h0 hγ hdoa hxStar k
      obtain ⟨x₀, hx₀_pos, hx₀⟩ := exists_rightEndpoint_pos_of_weibull μ h0 hγ hdoa
      have hx_nn : 0 ≤ xStar := ((EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)) ▸ hx₀_pos).le
      let D : ℕ → ℝ := fun n ↦ ((k + 1 : ℕ) : ℝ) * xStar - ceValue μ n (k + 1)
      let Dk : ℕ → ℝ := fun n ↦ (k : ℝ) * xStar - ceValue μ n k
      let q : ℕ → ℝ := fun n ↦ ceThreshold μ (n + 1) (k + 1)
      let p : ℕ → ℝ := fun n ↦ μ.real (Set.Ici (q n))
      let tailI : ℕ → ℝ := fun n ↦ ∫ u in Set.Ioi (q n), survivalFun μ u
      have hD_nn : ∀ n : ℕ, 0 ≤ D n := fun n ↦ sub_nonneg.mpr
        ((ceValue_le_dpValue μ hint n (k + 1)).trans
          (dpValue_le_mul_rightEndpoint μ hint hxStar hx_nn n (k + 1)))
      have hp_ge : ∀ n : ℕ, k + 1 ≤ n →
          ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ p n := fun n hn ↦ by
        have hp0 : 0 < 1 - ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          rw [sub_pos, div_lt_one (by positivity)]
          exact_mod_cast (by omega : k + 1 < n + 1)
        have hIio := Measure.measureReal_Iio_quantile_le μ hp0
        rw [← ceThreshold_def] at hIio
        have hdisj : Disjoint (Set.Ici (q n)) (Set.Iio (q n)) :=
          Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
        have hunion : Set.Ici (q n) ∪ Set.Iio (q n) = Set.univ := by ext x; simp
        have hpart : μ.real (Set.Ici (q n)) + μ.real (Set.Iio (q n)) = 1 := by
          rw [← measureReal_union hdisj measurableSet_Iio, hunion, probReal_univ]
        dsimp [p, q] at hpart ⊢
        linarith
      let β : ℕ → ℝ := fun n ↦ p n * Dk n + p n * max (xStar - q n) 0
      have hD_le : ∀ n : ℕ, k + 1 ≤ n →
          D (n + 1) ≤ (1 - ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * D n + β n := fun n hn ↦ by
        have hrec := ceValue_deficiency_rec_exact μ hint xStar n k
        dsimp only at hrec
        have ht1 : (1 - p n) * D n ≤ (1 - ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * D n :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left (hp_ge n hn) 1) (hD_nn n)
        have ht2 : p n * (xStar - q n) ≤ p n * max (xStar - q n) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) measureReal_nonneg
        have hI_nn : 0 ≤ tailI n := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
          survivalFun_nonneg μ _
        dsimp [D, Dk, β] at hrec ht1 ht2 ⊢
        linarith
      let u : ℕ → ℝ := fun n ↦ Nat.rec (D 0) (fun m prev ↦
        if m ≤ k then D (m + 1) else
          (1 - ((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * prev + β m) n
      have hu_ge : ∀ m : ℕ, D (k + 1 + m) ≤ u (k + 1 + m) := by
        intro m
        induction m with
        | zero =>
            rw [Nat.add_zero, show k + 1 = k.succ by rfl]
            dsimp [u]
            rw [ite_eq_left_iff.mpr (fun hc ↦ absurd le_rfl hc)]
        | succ m ihm =>
            rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega]
            dsimp [u]
            rw [ite_eq_right_iff.mpr (fun hc ↦ by omega)]
            have hcoeff : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) / ((k + 1 + m + 1 : ℕ) : ℝ) := by
              rw [sub_nonneg, div_le_one (by positivity)]
              exact_mod_cast (by omega : k + 1 ≤ k + 1 + m + 1)
            exact (hD_le (k + 1 + m) (by omega)).trans
              (add_le_add (mul_le_mul_of_nonneg_left ihm hcoeff) le_rfl)
      have hu_rec : ∀ᶠ n in atTop,
          u (n + 1) = (1 + (-((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) * u n + β n := by
        filter_upwards [eventually_gt_atTop k] with n hn
        dsimp [u]
        rw [ite_eq_right_iff.mpr (fun hc ↦ by omega)]
        ring
      have hα : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
          atTop (𝓝 (-((k + 1 : ℕ) : ℝ))) := by
        have h1 := tendsto_nat_div_succ.mul_const (-((k + 1 : ℕ) : ℝ))
        rw [one_mul] at h1
        exact h1.congr fun n ↦ by ring
      have hgap_q_zero : Tendsto (fun n : ℕ ↦ xStar - q n) atTop (𝓝 0) := by
        have hU_zero : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 0) := by
          have hlim : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 (xStar - xStar)) :=
            (tendsto_const_nhds (x := xStar)).sub
              (EReal.tendsto_coe.mp (hxStar ▸ (tendsto_quantile_one_sub_inv_rightEndpoint μ).congr
                fun n ↦ by rw [evtQuantile_eq_quantile_one_sub_inv]))
          rwa [sub_self] at hlim
        have hrat := tendsto_gap_ceThreshold_div_weibull μ hγ hdoa hxStar (Nat.succ_pos k)
        have hq0 : Tendsto (fun n : ℕ ↦ xStar - ceThreshold μ n (k + 1)) atTop (𝓝 0) := by
          have hm := hrat.mul hU_zero
          rw [mul_zero] at hm
          refine hm.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ ?_)
          have hgn : xStar - evtQuantile μ n ≠ 0 := (sub_pos.mpr
            (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
              (one_lt_two.trans_le (Nat.cast_le.mpr hn)))).ne'
          exact div_mul_cancel₀ _ hgn
        exact (hq0.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
      have hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 ((k + 1 : ℕ) : ℝ)) :=
        tendsto_nat_mul_of_succ
          (tendsto_mul_probs_ceThreshold_weibull μ hγ hdoa hxStar (Nat.succ_pos k)).2
      have hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n)
          atTop (𝓝 (((k + 1 : ℕ) : ℝ) * 0)) := by
        have hmax : Tendsto (fun n : ℕ ↦ max (xStar - q n) 0) atTop (𝓝 0) := by
          have h := hgap_q_zero.max (tendsto_const_nhds (x := (0 : ℝ)))
          rwa [max_self] at h
        have h1 := hnp.mul (ih.add hmax)
        rw [add_zero, mul_zero] at h1
        rw [mul_zero]
        exact h1.congr fun n ↦ by dsimp [β]; ring
      have hu_zero : Tendsto u atTop (𝓝 0) :=
        tendsto_of_linear_sa (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hu_rec hα hβ
      refine squeeze_zero' (Eventually.of_forall hD_nn) ?_ hu_zero
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
      rw [hm]
      exact hu_ge m

theorem tendsto_ceValue_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ceValue μ n k) atTop (𝓝 ((k : ℝ) * xStar)) := by
  cases k with
  | zero => exact absurd hk (by omega)
  | succ k =>
      have hdiff := tendsto_ceValue_deficiency_zero_weibull μ h0 hγ hdoa hxStar (k + 1)
      have hlim := (tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ) * xStar)).sub hdiff
      rw [sub_zero] at hlim
      exact hlim.congr fun n ↦ by ring

private theorem evtQuantile_uniformMeasure_zero_one {n : ℕ} (hn : 1 ≤ n) :
    evtQuantile (uniformMeasure 0 1) n = 1 - (n : ℝ)⁻¹ := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [evtQuantile_def, Measure.quantile_of_nonpos]
  · have hn_pos : (0 : ℝ) < n := by positivity
    have h1n : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hn2)
    have hp0 : 0 < 1 - (n : ℝ)⁻¹ := sub_pos.mpr h1n
    have hp1 : 1 - (n : ℝ)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hn_pos)
    have hcdf_eq : cdf (uniformMeasure 0 1) (1 - (n : ℝ)⁻¹) = 1 - (n : ℝ)⁻¹ := by
      rw [cdf_uniformMeasure zero_lt_one]
      split_ifs
      · linarith
      · linarith
      · ring
    have hle : evtQuantile (uniformMeasure 0 1) n ≤ 1 - (n : ℝ)⁻¹ := by
      rw [evtQuantile_def, one_div, Measure.quantile_le_iff _ hp0 hp1, hcdf_eq]
    have hcdf_le := Measure.le_cdf_quantile (uniformMeasure 0 1) hp1
    rw [← one_div, ← evtQuantile_def, one_div] at hcdf_le
    rw [cdf_uniformMeasure zero_lt_one] at hcdf_le
    split_ifs at hcdf_le with h0 h1
    · linarith
    · exact absurd (h1.trans hle) (not_le.mpr hp1)
    · linarith

private theorem uniformMeasure_zero_one_real_Ici {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (uniformMeasure 0 1).real (Set.Ici q) = 1 - q := by
  rw [Measure.real, uniformMeasure_Ici zero_lt_one hq0, sub_zero, div_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

private theorem log_succ_le_sum_Icc_inv :
    ∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹
  | 0 => by simp
  | n + 1 => by
      have ih := log_succ_le_sum_Icc_inv n
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hn2_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have hstep : Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          ((n + 1 : ℕ) : ℝ)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hn2_pos hn1_pos)
        have h2 : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hn1_pos.ne']; ring
        linarith
      have hsplit : Real.log ((n + 2 : ℕ) : ℝ) =
          Real.log ((n + 1 : ℕ) : ℝ) + Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_mul hn1_pos.ne' (div_pos hn2_pos hn1_pos).ne']
        congr 1; field_simp [hn1_pos.ne']
      rw [show (n + 1 + 1 : ℕ) = n + 2 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      linarith

theorem ceValue_gamma_le_neg_one_counterexample :
    let μ := uniformMeasure 0 1
    IsProbabilityMeasure μ ∧
    μ (Set.Iio 0) = 0 ∧
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 (-1)) ∧
    rightEndpoint μ = (1 : EReal) ∧
    Tendsto (fun n : ℕ ↦ ((1 : ℝ) * 1 - ceValue μ n 1) / (1 - evtQuantile μ n))
      atTop atTop ∧
    ¬ Tendsto (fun n : ℕ ↦ ((1 : ℝ) * 1 - ceValue μ n 1) / (1 - evtQuantile μ n))
      atTop (𝓝 (ceSeq (-1) 1)) := by
  dsimp only
  let μ := uniformMeasure 0 1
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure zero_lt_one
  have h0 : μ (Set.Iio 0) = 0 := by
    simpa [μ] using uniformMeasure_Iio zero_lt_one (zero_le_one : (0 : ℝ) ≤ 1)
  have hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 (-1)) := by
    have h1 := (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_generalizedExtremeValueMeasure
      μ one_pos one_pos 0).mp (inMaxDomainOfAttraction_uniformMeasure zero_lt_one)
    simpa using h1
  have hxStar : rightEndpoint μ = (1 : EReal) := rightEndpoint_uniformMeasure zero_lt_one
  have hint : Integrable id μ :=
    integrable_id_of_measure_Iio_zero_of_rightEndpoint_coe μ h0 hxStar
  have hsum : ∀ n : ℕ,
      (n : ℝ) * (1 - ceValue μ n 1) = (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hq : ceThreshold μ (n + 1) 1 = 1 - ((n + 1 : ℕ) : ℝ)⁻¹ := by
          rw [ceThreshold_eq_evtQuantile_div, Nat.cast_one, div_one,
            evtQuantile_uniformMeasure_zero_one (by omega : 1 ≤ n + 1)]
        have hq0 : 0 ≤ ceThreshold μ (n + 1) 1 := by
          rw [hq, sub_nonneg]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1))
        have hq1 : ceThreshold μ (n + 1) 1 ≤ 1 := by
          rw [hq]
          linarith [show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ by positivity]
        have hp : μ.real (Set.Ici (ceThreshold μ (n + 1) 1)) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
          rw [uniformMeasure_zero_one_real_Ici hq0 hq1, hq]
          ring
        have hI : ∫ u in Set.Ioi (ceThreshold μ (n + 1) 1), survivalFun μ u =
            (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
          rw [setIntegral_Ioi_eq_Ioo_of_rightEndpoint_coe μ hxStar,
            setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le hq1]
          have hcongr : ∫ u in ceThreshold μ (n + 1) 1..1, survivalFun μ u =
              ∫ u in ceThreshold μ (n + 1) 1..1, (1 - u) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [Set.uIcc_of_le hq1] at hu
            rw [survivalFun_def, cdf_uniformMeasure zero_lt_one]
            split_ifs
            · linarith [hq0.trans hu.1]
            · linarith [hu.2]
            · ring
          have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume
              (ceThreshold μ (n + 1) 1) 1 := intervalIntegrable_const
          have hint2 : IntervalIntegrable (fun u : ℝ ↦ u) volume
              (ceThreshold μ (n + 1) 1) 1 := continuousOn_id.intervalIntegrable
          rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
            intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_one, hq]
          ring
        have hrec := ceValue_deficiency_rec_exact μ hint 1 n 0
        dsimp only at hrec
        rw [show (0 + 1 : ℕ) = 1 from rfl, Nat.cast_zero, zero_mul, ceValue_zero_right,
          sub_zero, mul_zero, add_zero, Nat.cast_one, one_mul, hp, hI, hq] at hrec
        have hD : 1 - ceValue μ (n + 1) 1 =
            (1 - ((n + 1 : ℕ) : ℝ)⁻¹) * (1 - ceValue μ n 1) +
              (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by linarith
        have hmul : ((n + 1 : ℕ) : ℝ) * (1 - ceValue μ (n + 1) 1) =
            (n : ℝ) * (1 - ceValue μ n 1) + (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hD]; push_cast; field_simp [hn1]; ring
        rw [hmul, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        ring
  have hdiv_eq : ∀ n : ℕ, 1 ≤ n →
      ((1 : ℝ) * 1 - ceValue μ n 1) / (1 - evtQuantile μ n) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ := fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [one_mul, evtQuantile_uniformMeasure_zero_one hn, sub_sub_cancel, div_inv_eq_mul,
      mul_comm _ (n : ℝ), hsum n]
  have hlog : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact (Real.tendsto_log_atTop.comp hnat).const_mul_atTop (by norm_num)
  have htop : Tendsto (fun n : ℕ ↦ ((1 : ℝ) * 1 - ceValue μ n 1) / (1 - evtQuantile μ n))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hdiv_eq n hn]
    exact mul_le_mul_of_nonneg_left (log_succ_le_sum_Icc_inv n) (by norm_num)
  have hnot : ¬ Tendsto (fun n : ℕ ↦ ((1 : ℝ) * 1 - ceValue μ n 1) / (1 - evtQuantile μ n))
      atTop (𝓝 (ceSeq (-1) 1)) := by
    intro hnhds
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hnhds.eventually (Iio_mem_nhds (lt_add_one _)))
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (htop.eventually (eventually_ge_atTop (ceSeq (-1) 1 + 2)))
    linarith [hN (max N M) (le_max_left _ _), hM (max N M) (le_max_right _ _)]
  exact ⟨hprob, h0, hdoa, hxStar, htop, hnot⟩

/-! ### 3. Gumbel CE Value Asymptotics (`γ = 0`) -/

private theorem tendsto_ceValue_gumbel_smooth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {V aHat : ℕ → ℝ}
    (haHat_pos : ∀ᶠ n in atTop, 0 < aHat n)
    (ha_eq : (fun n : ℕ ↦ gumbelScale μ n) ~[atTop] aHat)
    (haHat_diff : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - aHat (n - 1) / aHat n)) atTop (𝓝 0))
    (hV_sub : Tendsto (fun n : ℕ ↦ (V n - evtQuantile μ n) / aHat n) atTop (𝓝 0))
    (hV_inc : Tendsto (fun n : ℕ ↦ (n : ℝ) * (V (n + 1) - V n) / aHat n) atTop (𝓝 1))
    (htail : ∀ B : ℝ, TendstoUniformlyOn
      (fun (n : ℕ) (y : ℝ) ↦
        ((n : ℝ) / aHat n) * ∫ u in Set.Ioi (V n + aHat n * y), survivalFun μ u)
      (fun y ↦ Real.exp (-y)) atTop (Set.Icc (-B) B)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (ceValue μ n k - (k : ℝ) * V n) / aHat n)
      atTop (𝓝 (-Real.log (k.factorial : ℝ)))
  | 0 => by simp
  | k + 1 => by
      have hint := integrable_id_of_gumbel μ h0 hdoa
      have ih := tendsto_ceValue_gumbel_smooth μ h0 hdoa haHat_pos ha_eq haHat_diff
        hV_sub hV_inc htail k
      let e : ℕ → ℝ := fun n ↦ (ceValue μ n (k + 1) - ((k + 1 : ℕ) : ℝ) * V n) / aHat n
      let ek : ℕ → ℝ := fun n ↦ (ceValue μ n k - (k : ℝ) * V n) / aHat n
      let q : ℕ → ℝ := fun n ↦ ceThreshold μ (n + 1) (k + 1)
      let p : ℕ → ℝ := fun n ↦ μ.real (Set.Ici (q n))
      let tailI : ℕ → ℝ := fun n ↦ ∫ u in Set.Ioi (q n), survivalFun μ u
      let α : ℕ → ℝ := fun n ↦ (1 - p n) * (aHat n / aHat (n + 1)) - 1
      let β : ℕ → ℝ := fun n ↦
        p n * (aHat n / aHat (n + 1)) * ek n -
          ((k + 1 : ℕ) : ℝ) * (V (n + 1) - V n) / aHat (n + 1) +
          p n * ((q n - V n) / aHat (n + 1)) + tailI n / aHat (n + 1)
      have hrec : ∀ᶠ n in atTop, e (n + 1) = (1 + α n) * e n + β n := by
        filter_upwards [haHat_pos, (tendsto_add_atTop_nat 1).eventually haHat_pos]
          with n haHn haHn1
        dsimp [e, ek, α, β, q, p, tailI]
        rw [ceValue_rec_exact μ hint n k]
        push_cast
        field_simp [haHn.ne', haHn1.ne']
        ring
      obtain ⟨haHat_rat, haHat_lin⟩ := tendsto_smooth_div_succ_and_diff haHat_pos haHat_diff
      rw [neg_zero] at haHat_lin
      have hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 ((k + 1 : ℕ) : ℝ)) :=
        tendsto_nat_mul_of_succ
          (tendsto_mul_probs_ceThreshold_gumbel μ hdoa (Nat.succ_pos k)).2
      let c : ℝ := ((k + 1 : ℕ) : ℝ)
      have hc : 0 < c := by positivity
      have hα : Tendsto (fun n : ℕ ↦ (n : ℝ) * α n) atTop (𝓝 (-c)) := by
        have h1 := haHat_lin.sub (hnp.mul haHat_rat)
        rw [mul_one, zero_sub] at h1
        exact h1.congr fun n ↦ by dsimp [α, c]; ring
      have ha_pos := tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
      have ha_rat : Tendsto (fun n : ℕ ↦ gumbelScale μ n / aHat n) atTop (𝓝 1) :=
        (Asymptotics.isEquivalent_iff_tendsto_one (haHat_pos.mono fun _ h ↦ h.ne')).mp ha_eq
      have hV_inc' : Tendsto (fun n : ℕ ↦ (n : ℝ) * (V (n + 1) - V n) / aHat (n + 1))
          atTop (𝓝 1) := by
        have h1 := hV_inc.mul haHat_rat
        rw [mul_one] at h1
        refine h1.congr' ?_
        filter_upwards [haHat_pos, (tendsto_add_atTop_nat 1).eventually haHat_pos]
          with n haHn haHn1
        field_simp [haHn.ne', haHn1.ne']
      have hq_shift : Tendsto (fun n : ℕ ↦ (q n - V n) / aHat (n + 1)) atTop
          (𝓝 (-Real.log ((k + 1 : ℕ) : ℝ))) := by
        have h1 := (tendsto_ceThreshold_sub_div_gumbel μ hdoa (Nat.succ_pos k)).mul ha_rat
        rw [mul_one] at h1
        have hqU_succ := h1.comp (tendsto_add_atTop_nat 1)
        have hqU_a : Tendsto (fun n : ℕ ↦ (q n - evtQuantile μ (n + 1)) / aHat (n + 1))
            atTop (𝓝 (-Real.log ((k + 1 : ℕ) : ℝ))) := by
          refine hqU_succ.congr' ?_
          filter_upwards [(tendsto_add_atTop_nat 1).eventually ha_pos,
            (tendsto_add_atTop_nat 1).eventually haHat_pos] with n han1 haHn1
          dsimp only [Function.comp_apply, q]
          push_cast at han1 haHn1 ⊢
          field_simp [han1.ne', haHn1.ne']
        have hU_diff : Tendsto (fun n : ℕ ↦ (evtQuantile μ (n + 1) - V (n + 1)) / aHat (n + 1))
            atTop (𝓝 0) := by
          have h0' := (hV_sub.neg).comp (tendsto_add_atTop_nat 1)
          rw [neg_zero] at h0'
          exact h0'.congr fun n ↦ by dsimp [Function.comp_apply]; push_cast; ring
        have hV_step : Tendsto (fun n : ℕ ↦ (V (n + 1) - V n) / aHat (n + 1)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have h2 := hV_inc'.mul hinv
          rw [mul_zero] at h2
          exact h2.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n _ ↦ by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp [hn0])
        have hsum := (hqU_a.add hU_diff).add hV_step
        rw [add_zero, add_zero] at hsum
        exact hsum.congr fun n ↦ by ring
      have hI_succ : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / aHat (n + 1)) * tailI n)
          atTop (𝓝 ((k + 1 : ℕ) : ℝ)) :=
        ((tendsto_ceThreshold_tailIntegral_gumbel μ hdoa haHat_pos ha_eq hV_sub htail
          (Nat.succ_pos k)).comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ rfl
      have hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop
          (𝓝 (c * (-Real.log ((k + 1).factorial : ℝ)))) := by
        have ht1 := ((hnp.mul haHat_rat).mul ih).congr fun n ↦ rfl
        have ht2 : Tendsto (fun n : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
            ((n : ℝ) * (V (n + 1) - V n) / aHat (n + 1))) atTop
            (𝓝 (((k + 1 : ℕ) : ℝ) * 1)) := hV_inc'.const_mul _
        have ht3 := (hnp.mul hq_shift).congr fun n ↦ rfl
        have ht4 : Tendsto (fun n : ℕ ↦ (n : ℝ) / aHat (n + 1) * tailI n) atTop
            (𝓝 (1 * ((k + 1 : ℕ) : ℝ))) := by
          refine (tendsto_nat_div_succ.mul hI_succ).congr'
            (((tendsto_add_atTop_nat 1).eventually haHat_pos).mono fun n _ ↦ ?_)
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          dsimp only; field_simp [hn1]
        have hsum := ((ht1.sub ht2).add ht3).add ht4
        have hfac : Real.log ((k + 1).factorial : ℝ) =
            Real.log (k.factorial : ℝ) + Real.log ((k + 1 : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
            (by positivity : (k.factorial : ℝ) ≠ 0), add_comm]
        have hlim_eq : ((k + 1 : ℕ) : ℝ) * 1 * (-Real.log (k.factorial : ℝ)) -
            ((k + 1 : ℕ) : ℝ) * 1 + ((k + 1 : ℕ) : ℝ) * (-Real.log ((k + 1 : ℕ) : ℝ)) +
            1 * ((k + 1 : ℕ) : ℝ) = c * (-Real.log ((k + 1).factorial : ℝ)) := by
          rw [hfac]; dsimp [c]; ring
        rw [hlim_eq] at hsum
        refine hsum.congr fun n ↦ ?_
        dsimp [β, ek]; ring
      exact tendsto_of_linear_sa hc hrec hα hβ

theorem tendsto_ceValue_gumbel_second_order (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (ceValue μ n k - (k : ℝ) * evtQuantile μ n) / gumbelScale μ n)
      atTop (𝓝 (-Real.log (k.factorial : ℝ))) := by
  obtain ⟨V, aHat, haHat_pos, ha_eq, haHat_diff, hV_sub, hV_inc, _, htail⟩ :=
    exists_smooth_gumbel_pair μ hdoa
  have h1 := tendsto_ceValue_gumbel_smooth μ h0 hdoa haHat_pos ha_eq haHat_diff
    hV_sub hV_inc htail k
  have ha_pos := tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
  have ha_rat : Tendsto (fun n : ℕ ↦ aHat n / gumbelScale μ n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (ha_pos.mono fun _ h ↦ h.ne')).mp ha_eq.symm
  have hprod := ha_rat.mul (h1.add (hV_sub.const_mul (k : ℝ)))
  rw [mul_zero, add_zero, one_mul] at hprod
  refine hprod.congr' ((ha_pos.and haHat_pos).mono fun n ⟨han, haHn⟩ ↦ ?_)
  field_simp [han.ne', haHn.ne']
  ring

theorem tendsto_ceValue_div_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ceValue μ n k / ((k : ℝ) * evtQuantile μ n)) atTop (𝓝 1) := by
  have h2 := tendsto_ceValue_gumbel_second_order μ h0 hdoa k
  have ha_U := tendsto_gumbelScale_div_evtQuantile_nat_zero μ h0 hdoa
  have hU_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
    tendsto_natCast_atTop_atTop.eventually
      (isSlowlyVarying_evtQuantile_gumbel μ h0 hdoa).eventually_pos
  have ha_pos := tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.add ((h2.mul ha_U).div_const (k : ℝ))
  rw [mul_zero, zero_div, add_zero] at hlim
  refine hlim.congr' ((hU_pos.and ha_pos).mono fun n ⟨hUn, han⟩ ↦ ?_)
  field_simp [hUn.ne', han.ne', hk0]
  ring

end Papers.arxiv_2602_18756
