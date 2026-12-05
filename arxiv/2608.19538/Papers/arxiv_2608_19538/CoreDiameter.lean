module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Mao, "A simple and practical
   $o(\sqrt{n})$-time algorithm for shortest paths in power law graphs", arXiv:2608.19538,
   https://arxiv.org/abs/2608.19538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2608_19538.ChungLu
public import Papers.arxiv_2608_19538.PowerLaw

import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Core Cardinality and Core Diameter (Lemma 2.4)

This module proves **Lemma 2.4** (`\label{lem:core}`, `main.tex`,
lines 568–578; Theorem 4 in Chung–Lu 2002) unconditionally under standard Lean axioms for every
fixed $\beta \in [2, 3)$ and every Chung–Lu power-law sequence family `F`:
1. $|S_C| = \Theta(n t^{1-\beta})$ (`lem_core_card_bounds`);
2. $\frac{\log |S_C|}{\log n} - (1 - \gamma(n)(\beta - 1)) \to 0$ (`lem_core_card_exponent`);
3. with high probability, the induced core subgraph $G[S_C]$ is connected and has diameter
   $\mathrm{diam}(G[S_C]) = O(\log \log n)$ (`lem_core_connected_and_diam`).

## Main results

- `Papers.arxiv_2608_19538.probReal_le_one`, `probReal_compl_ge`,
  `tendsto_prob_one_of_compl_le`: Reusable probability-measure union-bound helpers.
- `Papers.arxiv_2608_19538.lem_core_card_bounds`
- `Papers.arxiv_2608_19538.lem_core_card_exponent`
- `Papers.arxiv_2608_19538.lem_core_connected_and_diam`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2608_19538

section ProbHelpers

/-- Real-valued probability of any event is at most `1`. -/
theorem probReal_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Set Ω) : μ.real A ≤ 1 := by
  have h1 : μ.real A ≤ μ.real Set.univ :=
    measureReal_mono (Set.subset_univ A) (measure_ne_top μ Set.univ)
  have h2 : μ.real Set.univ = 1 := by simp [Measure.real_def]
  linarith

/-- Complement union-bound lower bound for a probability measure. -/
theorem probReal_compl_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hsub : Aᶜ ⊆ B) :
    1 - μ.real B ≤ μ.real A := by
  have h1 : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA
  have h2 : μ.real Aᶜ ≤ μ.real B := measureReal_mono hsub (measure_ne_top μ B)
  linarith

/-- Squeeze a sequence of event probabilities to `1` from a vanishing complement bound. -/
theorem tendsto_prob_one_of_compl_le {p e : ℕ → ℝ}
    (hp_le : ∀ᶠ n in atTop, p n ≤ 1) (hp_ge : ∀ᶠ n in atTop, 1 - e n ≤ p n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto p atTop (𝓝 1) := by
  have hlo : Tendsto (fun n ↦ 1 - e n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds hp_ge hp_le

end ProbHelpers

section LemmaCore

/-- **Lemma 2.4 (Part 1)** (`\label{lem:core}`, `main.tex`, line 571):
for every power-law sequence family `F`, the core size satisfies
$|S_C| = \Theta(n t^{1-\beta})$ eventually. -/
theorem lem_core_card_bounds {β : ℝ} (F : PowerLawSequenceFamily β) :
    ∀ᶠ n : ℕ in atTop,
      F.cLower * ((n + 1 : ℕ) : ℝ) * (coreThreshold (n + 1)) ^ (1 - β) ≤
        ((weightCore (F.weights (n + 1) (Nat.succ_pos n))).card : ℝ) ∧
      ((weightCore (F.weights (n + 1) (Nat.succ_pos n))).card : ℝ) ≤
        F.cUpper * ((n + 1 : ℕ) : ℝ) * (coreThreshold (n + 1)) ^ (1 - β) := by
  have hle_sqrt := (tendsto_add_atTop_nat 1).eventually
    (eventually_coreThreshold_le_mul_sqrt F.maxScale_pos)
  filter_upwards [eventually_ge_atTop (max 3 F.n₀), hle_sqrt] with n hn hsqrt
  have hn3 : 3 ≤ n + 1 := by omega
  have hnf : F.n₀ ≤ n + 1 := by omega
  have ht1 : 1 ≤ coreThreshold (n + 1) := one_le_coreThreshold hn3
  rw [weightCore_eq, Fintype.card_fin]
  exact ⟨F.tail_lower (n + 1) hnf _ ht1 hsqrt, F.tail_upper (n + 1) hnf _ ht1⟩

/-- **Lemma 2.4 (Part 2)** (`\label{lem:core}`, `main.tex`, line 572):
the core size exponent satisfies $\frac{\log |S_C|}{\log n} - (1 - \gamma(n)(\beta - 1)) \to 0$,
formalizing $|S_C| = n^{1 - \gamma(\beta - 1) + o(1)}$. -/
theorem lem_core_card_exponent {β : ℝ} (F : PowerLawSequenceFamily β) :
    Tendsto (fun n : ℕ ↦
      Real.log ((weightCore (F.weights (n + 1) (Nat.succ_pos n))).card : ℝ) /
        Real.log ((n + 1 : ℕ) : ℝ) - (1 - coreGamma (n + 1) * (β - 1)))
      atTop (𝓝 0) := by
  have hcL : 0 < F.cLower := F.cLower_pos
  have hcU : 0 < F.cUpper := F.cLower_pos.trans_le F.cLower_le_cUpper
  have hlo : Tendsto (fun n : ℕ ↦ Real.log F.cLower / Real.log ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hhi : Tendsto (fun n : ℕ ↦ Real.log F.cUpper / Real.log ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 3, lem_core_card_bounds F] with n hn ⟨hcard_lo, _⟩
    have hn3 : 3 ≤ n + 1 := by omega
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans (one_lt_log_nat hn3)
    have ht_pos : 0 < coreThreshold (n + 1) := zero_lt_one.trans_le (one_le_coreThreshold hn3)
    have hrhs_pos : 0 < F.cLower * ((n + 1 : ℕ) : ℝ) * (coreThreshold (n + 1)) ^ (1 - β) := by
      positivity
    have hlog_le := Real.log_le_log hrhs_pos hcard_lo
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hcL.ne' hn_pos.ne', Real.log_rpow ht_pos,
      coreThreshold_eq, Real.log_rpow hn_pos] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
    have hsimp : (Real.log F.cLower + Real.log ((n + 1 : ℕ) : ℝ) +
        (1 - β) * (coreGamma (n + 1) * Real.log ((n + 1 : ℕ) : ℝ))) /
          Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log F.cLower / Real.log ((n + 1 : ℕ) : ℝ) + (1 - coreGamma (n + 1) * (β - 1)) := by
      field_simp [hlog_pos.ne']
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 3, lem_core_card_bounds F] with n hn ⟨hcard_lo, hcard_hi⟩
    have hn3 : 3 ≤ n + 1 := by omega
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans (one_lt_log_nat hn3)
    have ht_pos : 0 < coreThreshold (n + 1) := zero_lt_one.trans_le (one_le_coreThreshold hn3)
    have hcard_pos : 0 < ((weightCore (F.weights (n + 1) (Nat.succ_pos n))).card : ℝ) := by
      have : 0 < F.cLower * ((n + 1 : ℕ) : ℝ) * (coreThreshold (n + 1)) ^ (1 - β) := by positivity
      linarith
    have hlog_le := Real.log_le_log hcard_pos hcard_hi
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hcU.ne' hn_pos.ne', Real.log_rpow ht_pos,
      coreThreshold_eq, Real.log_rpow hn_pos] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
    have hsimp : (Real.log F.cUpper + Real.log ((n + 1 : ℕ) : ℝ) +
        (1 - β) * (coreGamma (n + 1) * Real.log ((n + 1 : ℕ) : ℝ))) /
          Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log F.cUpper / Real.log ((n + 1 : ℕ) : ℝ) + (1 - coreGamma (n + 1) * (β - 1)) := by
      field_simp [hlog_pos.ne']
      ring
    linarith

private lemma shell_climb_edist_le {V : Type*} (G : SimpleGraph V) (S : Finset V)
    {K : ℕ} (L : ℕ → Finset V) (hsub : ∀ k ≤ K, L k ⊆ S)
    (hclimb : ∀ k < K, ∀ u ∈ L k, ∃ v ∈ L (k + 1), G.Adj u v) :
    ∀ j ≤ K, ∀ u (hu : u ∈ L (K - j)), ∃ (w : V) (hw : w ∈ L K),
      (G.induce (S : Set V)).edist ⟨u, hsub (K - j) (Nat.sub_le K j) hu⟩
        ⟨w, hsub K le_rfl hw⟩ ≤ j := by
  intro j
  induction j with
  | zero =>
    intro _ u hu
    have huK : u ∈ L K := by simpa only [Nat.sub_zero] using hu
    exact ⟨u, huK, by simp⟩
  | succ j ih =>
    intro hjK u hu
    have hklt : K - (j + 1) < K := by omega
    obtain ⟨v, hv, huv⟩ := hclimb (K - (j + 1)) hklt u hu
    have hstep : K - (j + 1) + 1 = K - j := by omega
    have hv' : v ∈ L (K - j) := hstep ▸ hv
    obtain ⟨w, hw, hvw⟩ := ih (by omega) v hv'
    refine ⟨w, hw, ?_⟩
    have huS : u ∈ S := hsub (K - (j + 1)) (Nat.sub_le _ _) hu
    have hvS : v ∈ S := hsub (K - j) (Nat.sub_le _ _) hv'
    have hwS : w ∈ S := hsub K le_rfl hw
    have hadj : (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := huv
    have h1 : (G.induce (S : Set V)).edist ⟨u, huS⟩ ⟨v, hvS⟩ = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr hadj
    calc (G.induce (S : Set V)).edist ⟨u, huS⟩ ⟨w, hwS⟩
        ≤ (G.induce (S : Set V)).edist ⟨u, huS⟩ ⟨v, hvS⟩ +
            (G.induce (S : Set V)).edist ⟨v, hvS⟩ ⟨w, hwS⟩ := SimpleGraph.edist_triangle
      _ = 1 + (G.induce (S : Set V)).edist ⟨v, hvS⟩ ⟨w, hwS⟩ := by rw [h1]
      _ ≤ 1 + (j : ℕ∞) := add_le_add_right hvw 1
      _ = ((j + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma connected_and_diam_le_of_edist_le {V : Type*} {G : SimpleGraph V}
    (hnon : Nonempty V) {d : ℕ} (hdist : ∀ u v : V, G.edist u v ≤ d) :
    G.Connected ∧ G.diam ≤ d := by
  have hpre : G.Preconnected := fun u v ↦ by
    have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) (hdist u v)
    exact SimpleGraph.edist_ne_top_iff_reachable.mp hne
  refine ⟨⟨hpre⟩, ?_⟩
  have hediam : G.ediam ≤ d := SimpleGraph.ediam_le_of_edist_le hdist
  exact ENat.toNat_le_of_le_natCast hediam

/-- **Lemma 2.4 (Part 3)** (`\label{lem:core}`, `main.tex`, lines 568–578; Theorem 4 in
Chung–Lu 2002): for every fixed $\beta \in [2, 3)$ and every power-law sequence family `F`,
there exists $C > 0$ such that with high probability $G[S_C]$ is connected and
$\mathrm{diam}(G[S_C]) \le C \log \log n$. -/
theorem lem_core_connected_and_diam {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3)
    (F : PowerLawSequenceFamily β) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ ↦
        (chungLuMeasure (F.weights (n + 1) (Nat.succ_pos n))).real
          {G : SimpleGraph (Fin (n + 1)) |
            (G.induce (weightCore (F.weights (n + 1) (Nat.succ_pos n)) :
                Set (Fin (n + 1)))).Connected ∧
              ((G.induce (weightCore (F.weights (n + 1) (Nat.succ_pos n)) :
                  Set (Fin (n + 1)))).diam : ℝ) ≤
                C * Real.log (Real.log ((n + 1 : ℕ) : ℝ))})
        atTop (𝓝 1) := by
  classical
  have h3β : 0 < 3 - β := sub_pos.mpr hβ3
  let ρ : ℝ := 1 + (3 - β) / 2
  have hρ_gt1 : 1 < ρ := by simp only [ρ]; linarith
  have hρ_sub : 0 < ρ - 1 := sub_pos.mpr hρ_gt1
  have hexp_ge : (3 - β) / 2 ≤ 1 - ρ * (β - 2) := by
    have hfac : 1 - ρ * (β - 2) = (3 - β) * (4 - β) / 2 := by simp only [ρ]; ring
    rw [hfac]
    nlinarith
  obtain ⟨CW, hCW_pos, hW_ev⟩ := F.totalWeight_le_mul_log hβ2
  let C : ℝ := 2 / (ρ - 1) + 5
  refine ⟨C, by positivity, ?_⟩
  let cTop : ℝ := F.maxScale / 2
  have hcTop_pos : 0 < cTop := by simp only [cTop]; linarith [F.maxScale_pos]
  let cStep : ℝ := F.cLower / (2 * CW)
  have hcStep_pos : 0 < cStep := div_pos F.cLower_pos (by linarith)
  let cHub : ℝ := (F.cLower / 2) * cTop ^ (1 - β) * (cTop ^ 2 / CW) ^ 2
  have hcHub_pos : 0 < cHub := by
    have h1 : 0 < F.cLower / 2 := by linarith [F.cLower_pos]
    have h2 : 0 < cTop ^ (1 - β) := Real.rpow_pos_of_pos hcTop_pos _
    have h3 : 0 < (cTop ^ 2 / CW) ^ 2 := by positivity
    positivity
  let err : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(cStep * ((n + 1 : ℕ) : ℝ) ^ (((3 - β) / 4) * coreGamma (n + 1)))) +
      ((n + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(cHub * ((n + 1 : ℕ) : ℝ) ^ ((3 - β) / 2) /
          (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2))
  have herr : Tendsto err atTop (𝓝 0) := by
    have h1 := (tendsto_sq_mul_exp_neg_rpow_coreGamma hcStep_pos
      (by positivity : 0 < (3 - β) / 4)).comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_sq_mul_exp_neg_rpow_div_log_sq hcHub_pos
      (by positivity : 0 < (3 - β) / 2)).comp (tendsto_add_atTop_nat 1)
    simpa [err] using h1.add h2
  refine tendsto_prob_one_of_compl_le (Eventually.of_forall fun _ ↦ probReal_le_one _) ?_ herr
  have h1_ev := (tendsto_add_atTop_nat 1).eventually hW_ev
  have h2_ev := (tendsto_add_atTop_nat 1).eventually
    (eventually_coreThreshold_le_mul_sqrt hcTop_pos)
  have h3_ev := ((tendsto_rpow_coreGamma_div_log_pow (by positivity : 0 < (3 - β) / 4) 1).comp
    (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1
  have h4_ev : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) ≤ F.cLower * cTop ^ (1 - β) * ((n + 1 : ℕ) : ℝ) ^ ((3 - β) / 2) := by
    have hlim := ((tendsto_rpow_atTop (by positivity : 0 < (3 - β) / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop
      (mul_pos F.cLower_pos (Real.rpow_pos_of_pos hcTop_pos (1 - β)))
    exact hlim.eventually_ge_atTop 4
  have h5_ev : ∀ᶠ n : ℕ in atTop,
      1 ≤ Real.log (Real.log ((n + 1 : ℕ) : ℝ)) ∧
        Nat.ceil (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) / (2 * (ρ - 1))) ≤ n + 1 := by
    have hll1 := (tendsto_log_log_nat.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1
    have hll_le : ∀ᶠ n : ℕ in atTop,
        Real.log (Real.log ((n + 1 : ℕ) : ℝ)) / (2 * (ρ - 1)) ≤ (n : ℝ) := by
      have hsub := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      simp only [one_mul, add_zero, pow_one] at hsub
      have hnat := hsub.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      filter_upwards [eventually_ge_atTop 3,
        hnat.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < ρ - 1))] with n hn hle
      have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
        zero_lt_one.trans (one_lt_log_nat (by omega))
      have hll_le_l : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hlog_pos]
      have h1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ (ρ - 1) * ((n + 1 : ℕ) : ℝ) :=
        (div_le_iff₀ hm_pos).mp hle
      rw [div_le_iff₀ (by positivity)]
      have hnm : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
      nlinarith
    filter_upwards [hll1, hll_le] with n h1 h2
    exact ⟨h1, Nat.ceil_le.mpr (h2.trans (by exact_mod_cast Nat.le_succ n))⟩
  filter_upwards [eventually_ge_atTop (max 3 F.n₀), h1_ev, h2_ev, h3_ev, h4_ev, h5_ev]
    with n hn hW_le ht_le htratio htop_card ⟨hll_ge1, hK_le_m⟩
  let m : ℕ := n + 1
  have hm3 : 3 ≤ m := by omega
  have hmf : F.n₀ ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat hm3)
  let W := F.weights m (Nat.succ_pos n)
  have hW_bound : totalWeight W ≤ CW * (m : ℝ) * Real.log (m : ℝ) := hW_le hmf
  let tTop : ℝ := cTop * Real.sqrt (m : ℝ)
  have ht1 : 1 ≤ coreThreshold m := one_le_coreThreshold hm3
  have htTop_ge1 : 1 ≤ tTop := ht1.trans ht_le
  have htTop_le_max : tTop ≤ F.maxScale * Real.sqrt (m : ℝ) := by
    simp only [tTop, cTop]
    nlinarith [F.maxScale_pos, Real.sqrt_nonneg (m : ℝ)]
  let K : ℕ := Nat.ceil (Real.log (Real.log (m : ℝ)) / (2 * (ρ - 1)))
  let s : ℕ → ℝ := fun k ↦ min tTop ((coreThreshold m) ^ (ρ ^ k))
  let L : ℕ → Finset (Fin m) := fun k ↦ weightTailFinset W (s k)
  have hs0 : s 0 = coreThreshold m := by
    simp only [s, pow_zero, Real.rpow_one]
    exact min_eq_right ht_le
  have hL0 : L 0 = weightCore W := by
    rw [weightCore_eq, Fintype.card_fin]
    simp only [L, hs0]
  have hsK : s K = tTop := by
    simp only [s]
    refine min_eq_left ?_
    have hK_ge : Real.log (Real.log (m : ℝ)) / (2 * (ρ - 1)) ≤ (K : ℝ) := Nat.le_ceil _
    have hbern : 1 + (K : ℝ) * (ρ - 1) ≤ ρ ^ K := by
      simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ρ - 1) K
    have hρK_ge : Real.log (Real.log (m : ℝ)) / 2 ≤ ρ ^ K := by
      have h1 : Real.log (Real.log (m : ℝ)) / 2 ≤ (K : ℝ) * (ρ - 1) := by
        have := mul_le_mul_of_nonneg_right hK_ge (by positivity : 0 ≤ 2 * (ρ - 1))
        rw [div_mul_cancel₀ _ (by positivity)] at this
        linarith
      linarith
    have hgamma_mul : (1 / 2 : ℝ) ≤ coreGamma m * ρ ^ K := by
      have hll_pos : 0 < Real.log (Real.log (m : ℝ)) := log_log_pos hm3
      rw [coreGamma_eq, one_div_mul_eq_div, le_div_iff₀ hll_pos]
      linarith
    have hpow : Real.sqrt (m : ℝ) ≤ (coreThreshold m) ^ (ρ ^ K) := by
      rw [coreThreshold_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) hgamma_mul
    have htTop_le_sqrt : tTop ≤ Real.sqrt (m : ℝ) := by
      simp only [tTop, cTop]
      nlinarith [F.maxScale_le_one, Real.sqrt_nonneg (m : ℝ)]
    exact htTop_le_sqrt.trans hpow
  have hs_ge1 : ∀ k, 1 ≤ s k := fun k ↦
    le_min htTop_ge1 (Real.one_le_rpow ht1 (pow_nonneg (by linarith) k))
  have hs_le_tTop : ∀ k, s k ≤ tTop := fun k ↦ min_le_left _ _
  have hs_mono : ∀ k, s k ≤ s (k + 1) := fun k ↦
    min_le_min_left tTop (Real.rpow_le_rpow_of_exponent_le ht1 (by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ ρ) k]))
  have hs_ge_t : ∀ k, coreThreshold m ≤ s k := fun k ↦ by
    induction k with
    | zero => rw [hs0]
    | succ k ih => exact ih.trans (hs_mono k)
  have hL_sub_core : ∀ k ≤ K, L k ⊆ weightCore W := fun k _ v hv ↦ by
    rw [← hL0, mem_weightTailFinset, hs0]
    exact (hs_ge_t k).trans ((mem_weightTailFinset W _ v).mp hv)
  have hL_card_ge : ∀ k, F.cLower * (m : ℝ) * (s k) ^ (1 - β) ≤ ((L k).card : ℝ) := fun k ↦
    F.tail_lower m hmf (s k) (hs_ge1 k) ((hs_le_tTop k).trans htTop_le_max)
  have htop_lower_eq : F.cLower * (m : ℝ) * tTop ^ (1 - β) =
      F.cLower * cTop ^ (1 - β) * (m : ℝ) ^ ((3 - β) / 2) := by
    simp only [tTop]
    rw [Real.mul_rpow hcTop_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hm_pos.le]
    have hm1 : (m : ℝ) * (m : ℝ) ^ ((1 / 2 : ℝ) * (1 - β)) = (m : ℝ) ^ ((3 - β) / 2) := by
      rw [← Real.rpow_one_add' hm_pos.le (by linarith : (1 : ℝ) + 1 / 2 * (1 - β) ≠ 0)]
      congr 1; ring
    calc F.cLower * (m : ℝ) * (cTop ^ (1 - β) * (m : ℝ) ^ ((1 / 2 : ℝ) * (1 - β)))
        = F.cLower * cTop ^ (1 - β) * ((m : ℝ) * (m : ℝ) ^ ((1 / 2 : ℝ) * (1 - β))) := by ring
      _ = F.cLower * cTop ^ (1 - β) * (m : ℝ) ^ ((3 - β) / 2) := by rw [hm1]
  have hL_card_ge4 : ∀ k, (4 : ℝ) ≤ ((L k).card : ℝ) := fun k ↦ by
    have h1 : tTop ^ (1 - β) ≤ (s k) ^ (1 - β) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hs_ge1 k)) (hs_le_tTop k) (by linarith)
    have h2 : F.cLower * (m : ℝ) * tTop ^ (1 - β) ≤ F.cLower * (m : ℝ) * (s k) ^ (1 - β) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg F.cLower_pos.le hm_pos.le)
    linarith [hL_card_ge k, htop_lower_eq]
  -- Bad events: shell-climbing failure and top-hub 2-hop failure.
  let badClimb : ℕ → Fin m → Set (SimpleGraph (Fin m)) := fun k u ↦
    {G | u ∈ L k ∧ ∀ v ∈ L (k + 1), ¬ G.Adj u v}
  let badHub : Fin m → Fin m → Set (SimpleGraph (Fin m)) := fun u v ↦
    {G | u ∈ L K ∧ v ∈ L K ∧ u ≠ v ∧
      ∀ x ∈ ((L K).erase u).erase v, ¬ (G.Adj u x ∧ G.Adj v x)}
  let goodEv : Set (SimpleGraph (Fin m)) :=
    {G : SimpleGraph (Fin m) |
      (G.induce (weightCore W : Set (Fin m))).Connected ∧
        ((G.induce (weightCore W : Set (Fin m))).diam : ℝ) ≤
          C * Real.log (Real.log (m : ℝ))}
  let badAll : Set (SimpleGraph (Fin m)) :=
    (⋃ k ∈ Finset.range K, ⋃ u : Fin m, badClimb k u) ∪
      (⋃ u : Fin m, ⋃ v : Fin m, badHub u v)
  have hcompl_sub : goodEvᶜ ⊆ badAll := by
    intro G hnotG
    by_contra hnotBad
    apply hnotG
    have hclimb : ∀ k < K, ∀ u ∈ L k, ∃ v ∈ L (k + 1), G.Adj u v := by
      intro k hk u hu
      by_contra hno; push Not at hno
      exact hnotBad (Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hk)
        (Set.mem_iUnion.mpr ⟨u, hu, hno⟩)))
    have hhub : ∀ u ∈ L K, ∀ v ∈ L K, u ≠ v →
        ∃ x ∈ ((L K).erase u).erase v, G.Adj u x ∧ G.Adj v x := by
      intro u hu v hv huv
      by_contra hno; push Not at hno
      exact hnotBad (Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
        ⟨v, hu, hv, huv, fun x hx h ↦ hno x hx h.1 h.2⟩⟩))
    have hnon_core : Nonempty (weightCore W : Set (Fin m)) := by
      have hpos : 0 < (weightCore W).card := by
        have h4 : (4 : ℝ) ≤ ((L 0).card : ℝ) := hL_card_ge4 0
        rw [hL0] at h4
        exact_mod_cast (by linarith : (0 : ℝ) < ((weightCore W).card : ℝ))
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨v, hv⟩⟩
    have hdist_all : ∀ a b : (weightCore W : Set (Fin m)),
        (G.induce (weightCore W : Set (Fin m))).edist a b ≤ (2 * K + 2 : ℕ) := by
      intro a b
      have ha0 : a.1 ∈ L (K - K) := by rw [Nat.sub_self, hL0]; exact a.2
      have hb0 : b.1 ∈ L (K - K) := by rw [Nat.sub_self, hL0]; exact b.2
      obtain ⟨wa, hwa, hda⟩ := shell_climb_edist_le G (weightCore W) L hL_sub_core hclimb
        K le_rfl a.1 ha0
      obtain ⟨wb, hwb, hdb⟩ := shell_climb_edist_le G (weightCore W) L hL_sub_core hclimb
        K le_rfl b.1 hb0
      have hwaS : wa ∈ weightCore W := hL_sub_core K le_rfl hwa
      have hwbS : wb ∈ weightCore W := hL_sub_core K le_rfl hwb
      have hwab : (G.induce (weightCore W : Set (Fin m))).edist ⟨wa, hwaS⟩ ⟨wb, hwbS⟩ ≤ 2 := by
        by_cases heq : wa = wb
        · subst heq; simp
        · obtain ⟨x, hx, hax, hbx⟩ := hhub wa hwa wb hwb heq
          have hxLK : x ∈ L K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          have hxS : x ∈ weightCore W := hL_sub_core K le_rfl hxLK
          have h1 : (G.induce (weightCore W : Set (Fin m))).edist ⟨wa, hwaS⟩ ⟨x, hxS⟩ = 1 :=
            SimpleGraph.edist_eq_one_iff_adj.mpr hax
          have h2 : (G.induce (weightCore W : Set (Fin m))).edist ⟨x, hxS⟩ ⟨wb, hwbS⟩ = 1 :=
            SimpleGraph.edist_eq_one_iff_adj.mpr hbx.symm
          calc (G.induce (weightCore W : Set (Fin m))).edist ⟨wa, hwaS⟩ ⟨wb, hwbS⟩
              ≤ (G.induce (weightCore W : Set (Fin m))).edist ⟨wa, hwaS⟩ ⟨x, hxS⟩ +
                  (G.induce (weightCore W : Set (Fin m))).edist ⟨x, hxS⟩ ⟨wb, hwbS⟩ :=
                SimpleGraph.edist_triangle
            _ = 1 + 1 := by rw [h1, h2]
            _ = 2 := rfl
      have hda' : (G.induce (weightCore W : Set (Fin m))).edist a ⟨wa, hwaS⟩ ≤ K := by
        convert hda using 1
      have hdb' : (G.induce (weightCore W : Set (Fin m))).edist ⟨wb, hwbS⟩ b ≤ K := by
        rw [SimpleGraph.edist_comm]
        convert hdb using 1
      calc (G.induce (weightCore W : Set (Fin m))).edist a b
          ≤ (G.induce (weightCore W : Set (Fin m))).edist a ⟨wa, hwaS⟩ +
              (G.induce (weightCore W : Set (Fin m))).edist ⟨wa, hwaS⟩ b :=
            SimpleGraph.edist_triangle
        _ ≤ (G.induce (weightCore W : Set (Fin m))).edist a ⟨wa, hwaS⟩ +
              ((G.induce (weightCore W : Set (Fin m))).edist ⟨wa, hwaS⟩ ⟨wb, hwbS⟩ +
                (G.induce (weightCore W : Set (Fin m))).edist ⟨wb, hwbS⟩ b) :=
            add_le_add_right SimpleGraph.edist_triangle _
        _ ≤ (K : ℕ∞) + (2 + (K : ℕ∞)) := add_le_add hda' (add_le_add hwab hdb')
        _ = ((2 * K + 2 : ℕ) : ℕ∞) := by push_cast; ring
    obtain ⟨hconn, hdiam⟩ := connected_and_diam_le_of_edist_le hnon_core hdist_all
    refine ⟨hconn, ?_⟩
    have hK_upper : (K : ℝ) < Real.log (Real.log (m : ℝ)) / (2 * (ρ - 1)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiam_real : ((G.induce (weightCore W : Set (Fin m))).diam : ℝ) ≤ 2 * (K : ℝ) + 2 := by
      exact_mod_cast hdiam
    have hbound : 2 * (K : ℝ) + 2 ≤ C * Real.log (Real.log (m : ℝ)) := by
      have h1 : 2 * (Real.log (Real.log (m : ℝ)) / (2 * (ρ - 1))) =
          (1 / (ρ - 1)) * Real.log (Real.log (m : ℝ)) := by field_simp [hρ_sub.ne']
      have h2 : 1 / (ρ - 1) ≤ 2 / (ρ - 1) := div_le_div_of_nonneg_right (by norm_num) hρ_sub.le
      simp only [C]
      nlinarith [hll_ge1, hK_upper, h1, h2]
    exact hdiam_real.trans hbound
  -- Bound shell-climbing failure probability via Lemma 2.3 (`lem_set_edge`).
  have hprob_climb : ∀ k ∈ Finset.range K, ∀ u : Fin m,
      (chungLuMeasure W).real (badClimb k u) ≤
        Real.exp (-(cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m))) := by
    intro k _ u
    by_cases hu : u ∈ L k
    · have hdisj : Disjoint ({u} : Finset (Fin m)) ((L (k + 1)).erase u) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u _)
      have hsub_ev : badClimb k u ⊆
          {G : SimpleGraph (Fin m) |
            (1 : ℕ∞) < G.edistSets (({u} : Finset (Fin m)) : Set (Fin m))
              (((L (k + 1)).erase u : Finset (Fin m)) : Set (Fin m))} := by
        intro G ⟨_, hno⟩
        simp only [Set.mem_ofPred_eq]
        rw [one_lt_edistSets_iff_no_adj G hdisj]
        intro a ha v hv
        rw [Finset.mem_singleton.mp ha]
        exact hno v (Finset.mem_of_mem_erase hv)
      have hvol_S : s k ≤ volume W {u} := by
        rw [volume_eq_sum, Finset.sum_singleton]
        exact (mem_weightTailFinset W (s k) u).mp hu
      have hcard_er : (F.cLower / 2) * (m : ℝ) * (s (k + 1)) ^ (1 - β) ≤
          (((L (k + 1)).erase u).card : ℝ) := by
        have h4 := hL_card_ge4 (k + 1)
        have hlo := hL_card_ge (k + 1)
        have her : ((L (k + 1)).card : ℝ) - 1 ≤ (((L (k + 1)).erase u).card : ℝ) := by
          by_cases hu' : u ∈ L (k + 1)
          · rw [Finset.card_erase_of_mem hu', Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu'⟩),
              Nat.cast_one]
          · rw [Finset.erase_eq_of_notMem hu']; linarith
        linarith
      have hvol_T : (F.cLower / 2) * (m : ℝ) * (s (k + 1)) ^ (2 - β) ≤
          volume W ((L (k + 1)).erase u) := by
        rw [volume_eq_sum]
        have hsum_ge : (((L (k + 1)).erase u).card : ℝ) * s (k + 1) ≤
            ∑ v ∈ (L (k + 1)).erase u, W.weight v := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun v hv ↦ ?_
          exact (mem_weightTailFinset W _ v).mp (Finset.mem_of_mem_erase hv)
        have hspos : 0 < s (k + 1) := zero_lt_one.trans_le (hs_ge1 (k + 1))
        have hpow_add : (s (k + 1)) ^ (1 - β) * s (k + 1) = (s (k + 1)) ^ (2 - β) := by
          conv_lhs => rhs; rw [← Real.rpow_one (s (k + 1))]
          rw [← Real.rpow_add hspos]; congr 1; ring
        calc (F.cLower / 2) * (m : ℝ) * (s (k + 1)) ^ (2 - β)
            = ((F.cLower / 2) * (m : ℝ) * (s (k + 1)) ^ (1 - β)) * s (k + 1) := by
              rw [← hpow_add]; ring
          _ ≤ (((L (k + 1)).erase u).card : ℝ) * s (k + 1) :=
              mul_le_mul_of_nonneg_right hcard_er hspos.le
          _ ≤ ∑ v ∈ (L (k + 1)).erase u, W.weight v := hsum_ge
      have hs_step : s (k + 1) ≤ (s k) ^ ρ := by
        by_cases hmin : tTop ≤ (coreThreshold m) ^ (ρ ^ k)
        · have hsk : s k = tTop := min_eq_left hmin
          rw [hsk]
          calc s (k + 1) ≤ tTop := hs_le_tTop (k + 1)
            _ = tTop ^ (1 : ℝ) := (Real.rpow_one tTop).symm
            _ ≤ tTop ^ ρ := Real.rpow_le_rpow_of_exponent_le htTop_ge1 hρ_gt1.le
        · push Not at hmin
          have hsk : s k = (coreThreshold m) ^ (ρ ^ k) := min_eq_right hmin.le
          rw [hsk, ← Real.rpow_mul (zero_lt_one.trans_le ht1).le, ← pow_succ]
          exact min_le_right _ _
      have hs_prod_ge : (coreThreshold m) ^ ((3 - β) / 2) ≤ s k * (s (k + 1)) ^ (2 - β) := by
        have hsk_pos : 0 < s k := zero_lt_one.trans_le (hs_ge1 k)
        have hsk1_pos : 0 < s (k + 1) := zero_lt_one.trans_le (hs_ge1 (k + 1))
        have h1 : ((s k) ^ ρ) ^ (2 - β) ≤ (s (k + 1)) ^ (2 - β) :=
          Real.rpow_le_rpow_of_nonpos hsk1_pos hs_step (by linarith)
        have h2 : s k * ((s k) ^ ρ) ^ (2 - β) = (s k) ^ (1 - ρ * (β - 2)) := by
          rw [← Real.rpow_mul hsk_pos.le]
          conv_lhs => lhs; rw [← Real.rpow_one (s k)]
          rw [← Real.rpow_add hsk_pos]; congr 1; ring
        have h3 : (coreThreshold m) ^ ((3 - β) / 2) ≤ (s k) ^ (1 - ρ * (β - 2)) :=
          (Real.rpow_le_rpow (zero_lt_one.trans_le ht1).le (hs_ge_t k) (by positivity)).trans
            (Real.rpow_le_rpow_of_exponent_le (hs_ge1 k) hexp_ge)
        calc (coreThreshold m) ^ ((3 - β) / 2)
            ≤ (s k) ^ (1 - ρ * (β - 2)) := h3
          _ = s k * ((s k) ^ ρ) ^ (2 - β) := h2.symm
          _ ≤ s k * (s (k + 1)) ^ (2 - β) := mul_le_mul_of_nonneg_left h1 hsk_pos.le
      have hc_le : cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m) ≤
          volume W {u} * volume W ((L (k + 1)).erase u) / totalWeight W := by
        have hsplit_t : (coreThreshold m) ^ ((3 - β) / 2) =
            (m : ℝ) ^ (((3 - β) / 4) * coreGamma m) * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m) := by
          rw [coreThreshold_eq, ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]
          congr 1; ring
        have hlog_le_t : Real.log (m : ℝ) ≤ (m : ℝ) ^ (((3 - β) / 4) * coreGamma m) := by
          simp only [pow_one] at htratio
          exact (one_le_div hlog_pos).mp htratio
        have hnum : cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m) *
            (CW * (m : ℝ) * Real.log (m : ℝ)) ≤
            volume W {u} * volume W ((L (k + 1)).erase u) := by
          have hmul_vols : s k * ((F.cLower / 2) * (m : ℝ) * (s (k + 1)) ^ (2 - β)) ≤
              volume W {u} * volume W ((L (k + 1)).erase u) :=
            mul_le_mul hvol_S hvol_T
              (mul_nonneg (mul_nonneg (by linarith [F.cLower_pos]) hm_pos.le)
                (Real.rpow_nonneg (zero_lt_one.trans_le (hs_ge1 (k + 1))).le _))
              (volume_nonneg W _)
          have h1 : cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m) *
              (CW * (m : ℝ) * Real.log (m : ℝ)) =
              (F.cLower / 2) * (m : ℝ) *
                ((m : ℝ) ^ (((3 - β) / 4) * coreGamma m) * Real.log (m : ℝ)) := by
            simp only [cStep]; field_simp [hCW_pos.ne']
          have hcL2 : 0 ≤ F.cLower / 2 := by linarith [F.cLower_pos]
          rw [h1]
          calc (F.cLower / 2) * (m : ℝ) *
                ((m : ℝ) ^ (((3 - β) / 4) * coreGamma m) * Real.log (m : ℝ))
              ≤ (F.cLower / 2) * (m : ℝ) *
                  ((m : ℝ) ^ (((3 - β) / 4) * coreGamma m) *
                    (m : ℝ) ^ (((3 - β) / 4) * coreGamma m)) := by gcongr
            _ = (F.cLower / 2) * (m : ℝ) * (coreThreshold m) ^ ((3 - β) / 2) := by
                rw [hsplit_t]
            _ ≤ (F.cLower / 2) * (m : ℝ) * (s k * (s (k + 1)) ^ (2 - β)) := by gcongr
            _ = s k * ((F.cLower / 2) * (m : ℝ) * (s (k + 1)) ^ (2 - β)) := by ring
            _ ≤ volume W {u} * volume W ((L (k + 1)).erase u) := hmul_vols
        calc cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m)
            = (cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m) *
                (CW * (m : ℝ) * Real.log (m : ℝ))) / (CW * (m : ℝ) * Real.log (m : ℝ)) := by
              field_simp [(show 0 < CW * (m : ℝ) * Real.log (m : ℝ) by positivity).ne']
          _ ≤ (volume W {u} * volume W ((L (k + 1)).erase u)) /
                (CW * (m : ℝ) * Real.log (m : ℝ)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (volume W {u} * volume W ((L (k + 1)).erase u)) / totalWeight W :=
              div_le_div_of_nonneg_left (mul_nonneg (volume_nonneg W _) (volume_nonneg W _))
                (totalWeight_pos W) hW_bound
      exact (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
        (lem_set_edge W {u} ((L (k + 1)).erase u) hdisj hc_le)
    · have hempty : badClimb k u = ∅ := by ext G; simp [badClimb, hu]
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  -- Bound top-hub 2-hop failure probability via `chungLuMeasure_real_no_common_neighbor`.
  have hprob_hub : ∀ u v : Fin m,
      (chungLuMeasure W).real (badHub u v) ≤
        Real.exp (-(cHub * (m : ℝ) ^ ((3 - β) / 2) / (Real.log (m : ℝ)) ^ 2)) := by
    intro u v
    by_cases huv : u ∈ L K ∧ v ∈ L K ∧ u ≠ v
    · rcases huv with ⟨huK, hvK, hne⟩
      let T : Finset (Fin m) := ((L K).erase u).erase v
      have huT : u ∉ T := fun h ↦ Finset.notMem_erase u _ (Finset.mem_of_mem_erase h)
      have hvT : v ∉ T := Finset.notMem_erase v _
      have hset : badHub u v = {G | ∀ x ∈ T, ¬ (G.Adj u x ∧ G.Adj v x)} := by
        ext G; simp [badHub, T, huK, hvK, hne]
      rw [hset, chungLuMeasure_real_no_common_neighbor W hne T huT hvT]
      have hpe : ∀ a b : Fin m, a ∈ L K → b ∈ L K →
          cTop ^ 2 / (CW * Real.log (m : ℝ)) ≤ edgeProb W a b := fun a b ha hb ↦ by
        have hwa : tTop ≤ W.weight a := by simpa [L, hsK] using (mem_weightTailFinset W _ a).mp ha
        have hwb : tTop ≤ W.weight b := by simpa [L, hsK] using (mem_weightTailFinset W _ b).mp hb
        rw [edgeProb_eq]
        have hnum : cTop ^ 2 * (m : ℝ) ≤ W.weight a * W.weight b := by
          calc cTop ^ 2 * (m : ℝ) = tTop * tTop := by
                simp only [tTop]; rw [mul_mul_mul_comm, Real.mul_self_sqrt hm_pos.le]; ring
            _ ≤ W.weight a * W.weight b := mul_le_mul hwa hwb (by positivity) (W.weight_nonneg a)
        calc cTop ^ 2 / (CW * Real.log (m : ℝ))
            = (cTop ^ 2 * (m : ℝ)) / (CW * (m : ℝ) * Real.log (m : ℝ)) := by
              field_simp [hm_pos.ne', hCW_pos.ne', hlog_pos.ne']
          _ ≤ (W.weight a * W.weight b) / (CW * (m : ℝ) * Real.log (m : ℝ)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (W.weight a * W.weight b) / totalWeight W :=
              div_le_div_of_nonneg_left (mul_nonneg (W.weight_nonneg a) (W.weight_nonneg b))
                (totalWeight_pos W) hW_bound
      have hprod : ∏ x ∈ T, (1 - edgeProb W u x * edgeProb W v x) ≤
          Real.exp (-((T.card : ℝ) * (cTop ^ 2 / (CW * Real.log (m : ℝ))) ^ 2)) := by
        have h1 : ∏ x ∈ T, (1 - edgeProb W u x * edgeProb W v x) ≤
            ∏ _x ∈ T, Real.exp (-((cTop ^ 2 / (CW * Real.log (m : ℝ))) ^ 2)) := by
          refine Finset.prod_le_prod₀ (fun x _ ↦ ?_) fun x hx ↦ ?_
          · nlinarith [edgeProb_nonneg W u x, edgeProb_le_one W u x,
              edgeProb_nonneg W v x, edgeProb_le_one W v x]
          · have hxK : x ∈ L K := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
            have hq : (cTop ^ 2 / (CW * Real.log (m : ℝ))) ^ 2 ≤
                edgeProb W u x * edgeProb W v x := by
              rw [sq]
              exact mul_le_mul (hpe u x huK hxK) (hpe v x hvK hxK) (by positivity)
                (edgeProb_nonneg W u x)
            linarith [Real.add_one_le_exp (-((cTop ^ 2 / (CW * Real.log (m : ℝ))) ^ 2))]
        refine h1.trans_eq ?_
        rw [Finset.prod_const, ← Real.exp_nat_mul]
        congr 1; ring
      have hTcard : (F.cLower / 2) * cTop ^ (1 - β) * (m : ℝ) ^ ((3 - β) / 2) ≤ (T.card : ℝ) := by
        have hLK_ge := hL_card_ge K
        rw [hsK, htop_lower_eq] at hLK_ge
        have h1 : ((L K).card : ℝ) - 1 ≤ (((L K).erase u).card : ℝ) := by
          rw [Finset.card_erase_of_mem huK, Nat.cast_sub (Finset.card_pos.mpr ⟨u, huK⟩),
            Nat.cast_one]
        have hv_er : v ∈ (L K).erase u := Finset.mem_erase.mpr ⟨hne.symm, hvK⟩
        have h2 : (((L K).erase u).card : ℝ) - 1 ≤ (T.card : ℝ) := by
          simp only [T]
          rw [Finset.card_erase_of_mem hv_er, Nat.cast_sub (Finset.card_pos.mpr ⟨v, hv_er⟩),
            Nat.cast_one]
        linarith
      refine hprod.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
      have hmul := mul_le_mul_of_nonneg_right hTcard
        (sq_nonneg (cTop ^ 2 / (CW * Real.log (m : ℝ))))
      refine (le_of_eq ?_).trans hmul
      simp only [cHub]
      field_simp [hCW_pos.ne', hlog_pos.ne']
    · have hempty : badHub u v = ∅ := by ext G; simp [badHub]; tauto
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  have hbad_le : (chungLuMeasure W).real badAll ≤ err n := by
    have hu : (chungLuMeasure W).real badAll ≤
        (chungLuMeasure W).real (⋃ k ∈ Finset.range K, ⋃ u : Fin m, badClimb k u) +
        (chungLuMeasure W).real (⋃ u : Fin m, ⋃ v : Fin m, badHub u v) :=
      measureReal_union_le _ _
    have h1 : (chungLuMeasure W).real (⋃ k ∈ Finset.range K, ⋃ u : Fin m, badClimb k u) ≤
        (m : ℝ) ^ 2 * Real.exp (-(cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m))) := by
      have ha := measureReal_biUnion_finset_le (μ := chungLuMeasure W) (Finset.range K)
        (fun k ↦ ⋃ u : Fin m, badClimb k u)
      have hb : ∀ k ∈ Finset.range K,
          (chungLuMeasure W).real (⋃ u : Fin m, badClimb k u) ≤
            (m : ℝ) * Real.exp (-(cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m))) := fun k hk ↦ by
        have hbi : (⋃ u : Fin m, badClimb k u) =
            ⋃ u ∈ (Finset.univ : Finset (Fin m)), badClimb k u := by ext G; simp
        rw [hbi]
        exact (measureReal_biUnion_finset_le _ _).trans
          ((Finset.sum_le_sum fun u _ ↦ hprob_climb k hk u).trans_eq (by simp [Finset.sum_const]))
      calc (chungLuMeasure W).real (⋃ k ∈ Finset.range K, ⋃ u : Fin m, badClimb k u)
          ≤ ∑ k ∈ Finset.range K,
              (m : ℝ) * Real.exp (-(cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m))) :=
            ha.trans (Finset.sum_le_sum hb)
        _ = (K : ℝ) *
              ((m : ℝ) * Real.exp (-(cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m)))) := by
            simp [Finset.sum_const]
        _ ≤ (m : ℝ) *
              ((m : ℝ) * Real.exp (-(cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m)))) := by
            gcongr
        _ = (m : ℝ) ^ 2 * Real.exp (-(cStep * (m : ℝ) ^ (((3 - β) / 4) * coreGamma m))) := by ring
    have h2 : (chungLuMeasure W).real (⋃ u : Fin m, ⋃ v : Fin m, badHub u v) ≤
        (m : ℝ) ^ 2 * Real.exp (-(cHub * (m : ℝ) ^ ((3 - β) / 2) / (Real.log (m : ℝ)) ^ 2)) := by
      have hbi : (⋃ u : Fin m, ⋃ v : Fin m, badHub u v) =
          ⋃ u ∈ (Finset.univ : Finset (Fin m)),
            ⋃ v ∈ (Finset.univ : Finset (Fin m)), badHub u v := by ext G; simp
      rw [hbi]
      calc (chungLuMeasure W).real
            (⋃ u ∈ (Finset.univ : Finset (Fin m)),
              ⋃ v ∈ (Finset.univ : Finset (Fin m)), badHub u v)
          ≤ ∑ u : Fin m, (chungLuMeasure W).real
              (⋃ v ∈ (Finset.univ : Finset (Fin m)), badHub u v) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ u : Fin m, ∑ v : Fin m, (chungLuMeasure W).real (badHub u v) :=
            Finset.sum_le_sum fun u _ ↦ measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _u : Fin m, ∑ _v : Fin m,
              Real.exp (-(cHub * (m : ℝ) ^ ((3 - β) / 2) / (Real.log (m : ℝ)) ^ 2)) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hprob_hub u v
        _ = (m : ℝ) ^ 2 *
              Real.exp (-(cHub * (m : ℝ) ^ ((3 - β) / 2) / (Real.log (m : ℝ)) ^ 2)) := by
            simp [Finset.sum_const, sq, mul_assoc]
    linarith
  have hge := probReal_compl_ge (μ := chungLuMeasure W)
    (Set.toFinite goodEv).measurableSet hcompl_sub
  exact (sub_le_sub_left hbad_le 1).trans hge

end LemmaCore

end Papers.arxiv_2608_19538
