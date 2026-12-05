module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.Connectivity.SmallComponents
public import Papers.arxiv_2602_02166.Defs
public import Papers.arxiv_2602_02166.Expansion
public import Papers.arxiv_2602_02166.IsolatedPoisson

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Connectivity Threshold for Unions of Random Graphs (`Lemma_1G` and `Theorem 1`)

This module proves Lemma `Lemma_1G` (asymptotic vanishing of intermediate connected components of
size `2 ≤ k ≤ n / 2`) and Theorem `T1` (the three-regime connectivity threshold for unions of
random simple graphs) from Section 1 and Section 2.2 of Bloznelis (`arXiv:2602.02166`).

## Main declarations

* **Sub-exponential and large component sums**: `tendsto_sum_subexpComponents`,
  `tendsto_sum_largeComponents`.
* **No intermediate components (`Lemma_1G`)**: `lemma1G`, `lemma1G_of_tendsto_or_atBot`.
* **Connectivity threshold (`Theorem 1`)**: `theorem1`,
  `theorem1_tendsto_one_of_tendsto_atBot`, `theorem1_tendsto_exp_of_tendsto`,
  `theorem1_tendsto_zero_of_tendsto_atTop`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 1 (`Theorem \ref{T1}`, `\ref{T1+}`):
  `theorem1`, `theorem1_tendsto_one_of_tendsto_atBot`, `theorem1_tendsto_exp_of_tendsto`,
  `theorem1_tendsto_zero_of_tendsto_atTop`.
* Section 2.2 (`Lemma \ref{Lemma_1G}`, `Proof of S_1 = o(1)`, `Proof of S_2 = o(1)`,
  `\ref{2026-01-30}`, `Proof of Theorem \ref{T1}`):
  `tendsto_sum_subexpComponents`, `tendsto_sum_largeComponents`, `lemma1G`,
  `lemma1G_of_tendsto_or_atBot`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Intermediate and Large Component Sums (`S_1 → 0` and `S_2 → 0`) -/

section MidAndLargeComponents

private lemma choose_le_exp_rpow {n k : ℕ} {β : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hk_ge : (n : ℝ) ^ β ≤ (k : ℝ)) :
    (n.choose k : ℝ) ≤ Real.exp (2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := hk_pos.le
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
    choose_le_pow_div_factorial n k
  have h2 : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) hk_nn k
  have h3 : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) ^ (1 - β) := by
    have hdiv : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) / (n : ℝ) ^ β :=
      div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hn_pos β) hk_ge
    refine hdiv.trans_eq ?_
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
  have h4 : ((n : ℝ) / (k : ℝ)) ^ k ≤ Real.exp ((1 - β) * (k : ℝ) * Real.log (n : ℝ)) := by
    calc ((n : ℝ) / (k : ℝ)) ^ k
        ≤ ((n : ℝ) ^ (1 - β)) ^ k :=
          pow_le_pow_left₀ (div_nonneg hn_pos.le hk_nn) h3 k
      _ = (n : ℝ) ^ ((1 - β) * (k : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - β)) k, ← Real.rpow_mul hn_pos.le]
      _ = Real.exp ((1 - β) * (k : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm ((n : ℝ).log)]
  have hsplit : (n : ℝ) ^ k / (Nat.factorial k : ℝ) =
      ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
    rw [div_pow]; field_simp [hk_pos.ne']
  calc (n.choose k : ℝ)
      ≤ ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := h1.trans_eq hsplit
    _ ≤ Real.exp ((1 - β) * (k : ℝ) * Real.log (n : ℝ)) * Real.exp (k : ℝ) :=
        mul_le_mul h4 h2 (div_nonneg (pow_nonneg hk_nn k) (Nat.cast_nonneg _))
          (Real.exp_pos _).le
    _ = Real.exp ((k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)

private lemma sum_Icc_pow_le_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, r ^ k ≤ r ^ a / (1 - r) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 a) (by linarith)
  · have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hshift : ∑ j ∈ Finset.range (b + 1 - a), r ^ (a + j) =
        r ^ a * ∑ j ∈ Finset.range (b + 1 - a), r ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ pow_add r a j
    have h1r : 0 < 1 - r := by linarith
    have hgeom : ∑ j ∈ Finset.range (b + 1 - a), r ^ j ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ h1r, geom_sum_mul_neg]
      have : 0 ≤ r ^ (b + 1 - a) := pow_nonneg hr0 _
      linarith
    rw [hshift]
    exact (mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr0 a)).trans_eq (by ring)

/-- Asymptotic vanishing of the intermediate-component sum `S_1`
(`K₀ N < k ≤ (n N) ^ β`) via `qBounds_univ`. -/
theorem tendsto_sum_subexpComponents {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {c₁ c₂ : ℝ}
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hm_le : ∀ᶠ N in atTop, (m N : ℝ) ≤ c₁ * n N * Real.log (n N))
    (hlam_le : ∀ᶠ N in atTop, lambdaVal (n N) (m N) (P N) (G N) 0 ≤ c₂)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {K₀ : ℕ → ℕ} (hK₀ : Tendsto K₀ atTop atTop) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β)),
      ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
        (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}) atTop (𝓝 0) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hq := qBounds_univ hSymm hn hm hUI hβ
  let x : ℝ := Real.exp (c₂ + 2 * c₁)
  have hx_nn : 0 ≤ x := (Real.exp_pos _).le
  let f : ℕ → ℝ := fun k ↦ x ^ k / (Nat.factorial k : ℝ)
  have hf_sum : Summable f := Real.summable_pow_div_factorial x
  have htail_lim : Tendsto (fun K : ℕ ↦ (∑' k, f k) - ∑ k ∈ Finset.range K, f k)
      atTop (𝓝 0) := by
    have h1 := hf_sum.hasSum.tendsto_sum_nat
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k, f k)).sub h1
  have hK₀1 : Tendsto (fun N ↦ K₀ N + 1) atTop atTop := by
    rw [tendsto_atTop_atTop] at hK₀ ⊢
    intro b; obtain ⟨N₀, hN₀⟩ := hK₀ b
    exact ⟨N₀, fun N hN ↦ (hN₀ N hN).trans (Nat.le_add_right _ 1)⟩
  have hcomp_lim : Tendsto (fun N ↦ (∑' k, f k) - ∑ k ∈ Finset.range (K₀ N + 1), f k)
      atTop (𝓝 0) := htail_lim.comp hK₀1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp_lim
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_ge_atTop 2, hm_le, hlam_le, hq] with N hn2 hmN hlamN hqN
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  have hlog_pos : 0 < Real.log (n N) := Real.log_pos (by exact_mod_cast (by omega : 1 < n N))
  have hbound : ∑ k ∈ Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β)),
      ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
        (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} ≤
      ∑ k ∈ Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β)), f k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk1, hkfl⟩ := Finset.mem_Icc.mp hk
    have hk_rpow : (k : ℝ) ≤ (n N : ℝ) ^ β :=
      (Nat.cast_le.mpr hkfl).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le β))
    have hU_le (U : Finset (Fin (n N)))
        (hU : U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k) :
        (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} ≤
          Real.exp (-(k : ℝ) * ((m N : ℝ) / n N) *
            (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N))) := by
      have h1 := probReal_isComponentSet_le_prod_qNonConnect (hIndep N) (hG N) U
      have h2 := hqN k (by omega) hk_rpow U (Finset.mem_powersetCard.mp hU).2
      exact h1.trans h2
    have hsum_U : ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
          (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} ≤
        ((n N).choose k : ℝ) * Real.exp (-(k : ℝ) * ((m N : ℝ) / n N) *
          (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N))) := by
      calc ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
            (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}
          ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
              Real.exp (-(k : ℝ) * ((m N : ℝ) / n N) *
                (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N))) :=
            Finset.sum_le_sum fun U hU ↦ hU_le U hU
        _ = ((n N).choose k : ℝ) * Real.exp (-(k : ℝ) * ((m N : ℝ) / n N) *
              (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N))) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have hch : ((n N).choose k : ℝ) ≤
        Real.exp ((k : ℝ) * Real.log (n N)) / (Nat.factorial k : ℝ) := by
      refine (choose_le_pow_div_factorial (n N) k).trans_eq ?_
      conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
    have hm_div : (m N : ℝ) / ((n N : ℝ) * Real.log (n N)) ≤ c₁ := by
      rw [div_le_iff₀ (mul_pos hn_pos hlog_pos)]
      linarith [hmN]
    have hexp_le : Real.exp ((k : ℝ) * Real.log (n N)) *
          Real.exp (-(k : ℝ) * ((m N : ℝ) / n N) *
            (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N))) ≤ x ^ k := by
      rw [← Real.exp_add, show x ^ k = Real.exp ((k : ℝ) * (c₂ + 2 * c₁)) by
        dsimp only [x]; rw [← Real.exp_nat_mul, mul_comm]]
      refine Real.exp_le_exp.mpr ?_
      have hident : (k : ℝ) * Real.log (n N) + (-(k : ℝ) * ((m N : ℝ) / n N) *
          (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N))) =
          (k : ℝ) * (lambdaVal (n N) (m N) (P N) (G N) 0 +
            2 * ((m N : ℝ) / ((n N : ℝ) * Real.log (n N)))) := by
        rw [lambdaVal_def, Nat.cast_zero, zero_mul, add_zero]
        field_simp [hn_pos.ne', hlog_pos.ne']; ring
      rw [hident]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [hlamN, hm_div]
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
          (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}
        ≤ (Real.exp ((k : ℝ) * Real.log (n N)) / (Nat.factorial k : ℝ)) *
            Real.exp (-(k : ℝ) * ((m N : ℝ) / n N) *
              (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N))) :=
          hsum_U.trans (mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le)
      _ = (Real.exp ((k : ℝ) * Real.log (n N)) *
            Real.exp (-(k : ℝ) * ((m N : ℝ) / n N) *
              (kappaVal (n N) (m N) (P N) (G N) - 2 / Real.log (n N)))) /
            (Nat.factorial k : ℝ) := by ring
      _ ≤ x ^ k / (Nat.factorial k : ℝ) := div_le_div_of_nonneg_right hexp_le hfac_pos.le
  have hdisj : Disjoint (Finset.range (K₀ N + 1))
      (Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Icc] at hk2
    omega
  have hsum_le : ∑ k ∈ Finset.range (K₀ N + 1) ∪
        Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β)), f k ≤ ∑' k, f k :=
    hf_sum.sum_le_tsum _ fun k _ ↦ div_nonneg (pow_nonneg hx_nn k) (Nat.cast_nonneg _)
  rw [Finset.sum_union hdisj] at hsum_le
  exact hbound.trans (by linarith)

/-- Asymptotic vanishing of the large-component sum `S_2` (`(n N) ^ β < k ≤ n N / 2`) via
`qBounds_half` for a fixed constant `β = 1 - a₀ / (2 * k₁)`. -/
theorem tendsto_sum_largeComponents {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (c₂ : ℝ) (hn : Tendsto n atTop atTop)
    (hlam_le : ∀ᶠ N in atTop, lambdaVal (n N) (m N) (P N) (G N) 0 ≤ c₂)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun N ↦ ∑ k ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) (n N / 2),
        ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
          (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}) atTop (𝓝 0) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  obtain ⟨k₀, k₁, hk₀_pos, hκ_ev⟩ := exists_bounds_kappaVal hG hUI hα
  let a₀ : ℝ := (Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop) / 2
  have ha₀_pos : 0 < a₀ := half_pos hα
  have ha₀_lt : a₀ < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop :=
    half_lt_self hα
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun N ↦ alphaVal_nonneg (n N) (m N) (P N) (G N))⟩
  have hα_ev : ∀ᶠ N in atTop, a₀ < alphaVal (n N) (m N) (P N) (G N) :=
    Filter.eventually_lt_of_lt_liminf ha₀_lt hbdd_ge
  have hk₁_ge : 2 * a₀ < k₁ := by
    obtain ⟨N₀, hα₀, hκ₀⟩ := (hα_ev.and hκ_ev).exists
    have h2 : 2 * alphaVal (n N₀) (m N₀) (P N₀) (G N₀) ≤ kappaVal (n N₀) (m N₀) (P N₀) (G N₀) :=
      kappaVal_ge_two_mul_alphaVal (hG N₀)
    linarith [hκ₀.2]
  have hk₁_pos : 0 < k₁ := by linarith
  let β : ℝ := 1 - a₀ / (2 * k₁)
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [β]
      have : a₀ / (2 * k₁) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
        linarith
      linarith
    · dsimp only [β]
      have : 0 < a₀ / (2 * k₁) := div_pos ha₀_pos (by linarith)
      linarith
  refine ⟨β, hβ_mem, ?_⟩
  have hβ_pos : 0 < β := hβ_mem.1
  have hnR : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hrpow_top : Tendsto (fun N ↦ (n N : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ_pos).comp hnR
  have hlog_top : Tendsto (fun N ↦ Real.log (n N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnR
  let r : ℝ := Real.exp (-1)
  have hr0 : 0 < r := Real.exp_pos (-1)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hK₁_top : Tendsto (fun N ↦ Nat.floor ((n N : ℝ) ^ β) + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hrpow_top.eventually_ge_atTop (M : ℝ))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have h1 := (hN₀ N hN).trans_lt (Nat.lt_floor_add_one ((n N : ℝ) ^ β))
    exact_mod_cast h1.le
  have hgeom_lim : Tendsto (fun N ↦ r ^ (Nat.floor ((n N : ℝ) ^ β) + 1) / (1 - r))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun N ↦ r ^ (Nat.floor ((n N : ℝ) ^ β) + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp hK₁_top
    simpa only [zero_div] using hpow.div_const (1 - r)
  have hlin_top : Tendsto (fun N ↦ (a₀ / (2 * k₁)) * Real.log (n N) - (2 + (a₀ / k₁) * c₂))
      atTop atTop := by
    simp_rw [sub_eq_add_neg]
    exact (hlog_top.const_mul_atTop (div_pos ha₀_pos (by linarith))).atTop_add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom_lim
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_ge_atTop 2, hlam_le, hκ_ev, hα_ev,
    hrpow_top.eventually_ge_atTop 1, hlog_top.eventually_ge_atTop c₂,
    hlin_top.eventually_ge_atTop 1] with N hn2 hlamN hκN hαN hrpow1 hlogc2 hlin1
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  have hsum_k : ∑ k ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) (n N / 2),
      ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
        (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} ≤
      ∑ k ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) (n N / 2), r ^ k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
    have hk_gt_rpow : (n N : ℝ) ^ β < (k : ℝ) := by
      have h1 : (n N : ℝ) ^ β < ((Nat.floor ((n N : ℝ) ^ β) + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      exact h1.trans_le (Nat.cast_le.mpr hk_lo)
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := hrpow1.trans_lt hk_gt_rpow
      exact_mod_cast this.le
    have hk2n : 2 * k ≤ n N := by omega
    have hU_le (U : Finset (Fin (n N)))
        (hU : U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k) :
        (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} ≤
          Real.exp (-alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N)) := by
      have h1 := probReal_isComponentSet_le_prod_qNonConnect (hIndep N) (hG N) U
      have h2 := qBounds_half hn2 hk2n (hSymm N) (Finset.mem_powersetCard.mp hU).2
      refine (h1.trans h2).trans (Real.exp_le_exp.mpr ?_)
      have hhalf : (1 / 2 : ℝ) ≤ ((n N : ℝ) - k) / ((n N : ℝ) - 1) := by
        have hnR2 : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn2
        have hkR : 2 * (k : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hk2n
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hcoeff_nn : 0 ≤ 2 * alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N) := by
        refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (alphaVal_nonneg _ _ _ _)) (Nat.cast_nonneg k)) (by positivity)
      calc -2 * alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N) *
              (((n N : ℝ) - k) / ((n N : ℝ) - 1))
          = -(2 * alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N)) *
              (((n N : ℝ) - k) / ((n N : ℝ) - 1)) := by ring
        _ ≤ -(2 * alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N)) *
              (1 / 2 : ℝ) := by
            have := mul_le_mul_of_nonneg_left hhalf hcoeff_nn
            linarith
        _ = -alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N) := by ring
    have hsum_U : ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
          (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} ≤
        ((n N).choose k : ℝ) *
          Real.exp (-alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N)) := by
      calc ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
            (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}
          ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
              Real.exp (-alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N)) :=
            Finset.sum_le_sum fun U hU ↦ hU_le U hU
        _ = ((n N).choose k : ℝ) *
              Real.exp (-alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have hch := choose_le_exp_rpow (by omega) hk1 hk_gt_rpow.le
    have hκ_pos : 0 < kappaVal (n N) (m N) (P N) (G N) := lt_of_lt_of_le hk₀_pos hκN.1
    have hm_div_ge : (Real.log (n N) - c₂) / k₁ ≤ (m N : ℝ) / n N := by
      have hlam_eq : (m N : ℝ) / n N =
          (Real.log (n N) - lambdaVal (n N) (m N) (P N) (G N) 0) /
            kappaVal (n N) (m N) (P N) (G N) := by
        rw [lambdaVal_def, Nat.cast_zero, zero_mul, add_zero]
        field_simp [hκ_pos.ne']
        ring
      rw [hlam_eq]
      have hnum_le : Real.log (n N) - c₂ ≤
          Real.log (n N) - lambdaVal (n N) (m N) (P N) (G N) 0 := by
        linarith
      calc (Real.log (n N) - c₂) / k₁
          ≤ (Real.log (n N) - c₂) / kappaVal (n N) (m N) (P N) (G N) :=
            div_le_div_of_nonneg_left (by linarith) hκ_pos hκN.2
        _ ≤ (Real.log (n N) - lambdaVal (n N) (m N) (P N) (G N) 0) /
              kappaVal (n N) (m N) (P N) (G N) :=
            div_le_div_of_nonneg_right hnum_le hκ_pos.le
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hexp_le : Real.exp (2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n N)) *
          Real.exp (-alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N)) ≤ r ^ k := by
      rw [← Real.exp_add, show r ^ k = Real.exp ((k : ℝ) * (-1)) by
        dsimp only [r]; rw [← Real.exp_nat_mul, mul_comm]]
      refine Real.exp_le_exp.mpr ?_
      have hα_prod : a₀ * ((Real.log (n N) - c₂) / k₁) ≤
          alphaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) :=
        mul_le_mul hαN.le hm_div_ge (div_nonneg (by linarith) hk₁_pos.le)
          (alphaVal_nonneg _ _ _ _)
      have h_alg_eq : a₀ * ((Real.log (n N) - c₂) / k₁) =
          (a₀ / k₁) * Real.log (n N) - (a₀ / k₁) * c₂ := by ring
      have h_half_eq : (a₀ / (2 * k₁)) * Real.log (n N) - (a₀ / k₁) * Real.log (n N) =
          -((a₀ / (2 * k₁)) * Real.log (n N)) := by ring
      have h1β : 1 - β = a₀ / (2 * k₁) := by dsimp only [β]; ring
      have halg : 2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n N) +
            (-alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N)) ≤
          (k : ℝ) * (-( (a₀ / (2 * k₁)) * Real.log (n N) - (2 + (a₀ / k₁) * c₂) )) := by
        have hstep1 : 2 + (1 - β) * Real.log (n N) -
              alphaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) ≤
            -((a₀ / (2 * k₁)) * Real.log (n N) - (2 + (a₀ / k₁) * c₂)) := by
          rw [h1β]
          linarith [hα_prod, h_alg_eq, h_half_eq]
        calc 2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n N) +
              (-alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N))
            = (k : ℝ) * (2 + (1 - β) * Real.log (n N) -
                alphaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) := by ring
          _ ≤ (k : ℝ) * (-((a₀ / (2 * k₁)) * Real.log (n N) - (2 + (a₀ / k₁) * c₂))) :=
              mul_le_mul_of_nonneg_left hstep1 hk_nn
      exact halg.trans (mul_le_mul_of_nonneg_left (by linarith) hk_nn)
    calc ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
          (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}
        ≤ Real.exp (2 * (k : ℝ) + (1 - β) * (k : ℝ) * Real.log (n N)) *
            Real.exp (-alphaVal (n N) (m N) (P N) (G N) * (k : ℝ) * ((m N : ℝ) / n N)) :=
          hsum_U.trans (mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le)
      _ ≤ r ^ k := hexp_le
  exact hsum_k.trans (sum_Icc_pow_le_geom hr0.le hr1 _ _)

end MidAndLargeComponents

/-! ### 2. Lemma `Lemma_1G`: Vanishing of Intermediate Components -/

section Lemma1G

/-- **Vanishing of intermediate connected components**: under
`(m N : ℝ) ≤ c₁ * n N * Real.log (n N)`, `lambdaVal (n N) (m N) (P N) (G N) 0 ≤ c₂`,
`UniformlyIntegrableXLogX`, and `0 < liminf_N alpha_N`, the probability of having a connected
component of size `2 ≤ k ≤ n_N / 2` tends to `0`. -/
theorem lemma1G {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hm_le : ∀ᶠ N in atTop, (m N : ℝ) ≤ c₁ * n N * Real.log (n N))
    (hlam_le : ∀ᶠ N in atTop, lambdaVal (n N) (m N) (P N) (G N) 0 ≤ c₂)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop) :
    Tendsto (fun N ↦ (P N).real {ω | HasMidComponent (unionGraph (G N · ω)) 2}) atTop (𝓝 0) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨c₁, ?_⟩
    filter_upwards [hm_le, hn.eventually_ge_atTop 2] with N hmN hn2
    have hnR : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn2
    have hlog_nn : 0 ≤ Real.log (n N) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (by linarith) hlog_nn)]
    simpa [mul_assoc] using hmN
  have h2 := tendsto_secondMoment_div_n_div_log hG hn hUI
  obtain ⟨φ, hφ_pos, hφ_lim, hφ_ev⟩ := exists_phi_bounds hG hn hmO h2
  let K₀ := smallCompCutoff n φ c₁ c₂
  have hS0 := tendsto_sum_smallComponents hc₁ hn hm hm_le hlam_le hIndep hSymm hUI
    hφ_pos hφ_lim (hφ_ev.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  obtain ⟨β, hβ, hS2⟩ := tendsto_sum_largeComponents c₂ hn hlam_le hIndep hSymm hUI hα
  have hS1 := tendsto_sum_subexpComponents hn hm hm_le hlam_le hIndep hSymm hUI hβ
    (tendsto_smallCompCutoff c₁ c₂ hn hφ_pos hφ_lim)
  have htot_lim : Tendsto (fun N ↦
      (∑ k ∈ Finset.Icc 2 (K₀ N), ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
        (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}) +
      (∑ k ∈ Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β)),
        ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
          (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}) +
      (∑ k ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) (n N / 2),
        ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
          (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U})) atTop (𝓝 0) := by
    simpa only [add_zero] using (hS0.add hS1).add hS2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun N ↦ ?_)
  have hunion_sub : {ω | HasMidComponent (unionGraph (G N · ω)) 2} ⊆
      ⋃ k ∈ Finset.Icc 2 (n N / 2), {ω | 0 < compCountOfSize (unionGraph (G N · ω)) k} := by
    intro ω hω
    obtain ⟨k, hk2, hk_half, hk_pos⟩ := hasMidComponent_iff.mp hω
    rw [Fintype.card_fin] at hk_half
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk2, by omega⟩, hk_pos⟩⟩
  have hprob_le_sum : (P N).real {ω | HasMidComponent (unionGraph (G N · ω)) 2} ≤
      ∑ k ∈ Finset.Icc 2 (n N / 2),
        (P N).real {ω | 0 < compCountOfSize (unionGraph (G N · ω)) k} :=
    (measureReal_mono hunion_sub (measure_ne_top (P N) _)).trans
      (measureReal_biUnion_finset_le _ _)
  have hk_eq_sum (k : ℕ) : (P N).real {ω | 0 < compCountOfSize (unionGraph (G N · ω)) k} ≤
      ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
        (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} := by
    let Z : Ω N → ℕ := fun ω ↦ compCountOfSize (unionGraph (G N · ω)) k
    have hUG : AEMeasurable (fun ω ↦ unionGraph (G N · ω)) (P N) :=
      aemeasurable_unionGraph (hG N)
    have hZ_ae : AEMeasurable Z (P N) :=
      (measurable_of_simpleGraph (fun H ↦ compCountOfSize H k)).comp_aemeasurable hUG
    have hnull : NullMeasurableSet {ω | 0 < Z ω} (P N) :=
      hZ_ae.nullMeasurable measurableSet_Ioi
    have hZ_int : Integrable (fun ω ↦ (Z ω : ℝ)) (P N) :=
      integrable_of_aemeasurable_simpleGraph hUG fun H ↦ (compCountOfSize H k : ℝ)
    have hmarkov : (P N).real {ω | 0 < Z ω} ≤ ∫ ω, (Z ω : ℝ) ∂(P N) := by
      calc (P N).real {ω | 0 < Z ω}
          = ∫ ω, {ω | 0 < Z ω}.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P N) := by
            rw [integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ ω, (Z ω : ℝ) ∂(P N) :=
            integral_mono ((integrable_const 1).indicator₀ hnull) hZ_int fun ω ↦ by
              by_cases hω : 0 < Z ω
              · rw [Set.indicator_of_mem hω]; exact_mod_cast hω
              · rw [Set.indicator_of_notMem hω]; exact Nat.cast_nonneg _
    have hcast : (fun ω ↦ (Z ω : ℝ)) = fun ω ↦
        ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
          ({K : SimpleGraph (Fin (n N)) | IsComponentSet K U}).indicator
            (1 : SimpleGraph (Fin (n N)) → ℝ) (unionGraph (G N · ω)) := by
      ext ω; exact compCountOfSize_cast_eq_sum_powersetCard _ k
    have hint_U (U : Finset (Fin (n N))) :
        Integrable (fun ω ↦ ({K : SimpleGraph (Fin (n N)) | IsComponentSet K U}).indicator
          (1 : SimpleGraph (Fin (n N)) → ℝ) (unionGraph (G N · ω))) (P N) :=
      integrable_of_aemeasurable_simpleGraph hUG _
    have hU_eq (U : Finset (Fin (n N))) :
        ∫ ω, ({K : SimpleGraph (Fin (n N)) | IsComponentSet K U}).indicator
          (1 : SimpleGraph (Fin (n N)) → ℝ) (unionGraph (G N · ω)) ∂(P N) =
        (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U} := by
      have hs : NullMeasurableSet {ω | IsComponentSet (unionGraph (G N · ω)) U} (P N) :=
        hUG.nullMeasurableSet_preimage (measurableSet_of_simpleGraph
          {K : SimpleGraph (Fin (n N)) | IsComponentSet K U})
      have hind : (fun ω ↦ ({K : SimpleGraph (Fin (n N)) | IsComponentSet K U}).indicator
            (1 : SimpleGraph (Fin (n N)) → ℝ) (unionGraph (G N · ω))) =
          {ω | IsComponentSet (unionGraph (G N · ω)) U}.indicator (fun _ ↦ 1) := by
        ext ω; by_cases hω : IsComponentSet (unionGraph (G N · ω)) U <;> simp [hω]
      rw [hind, integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]
    refine hmarkov.trans_eq ?_
    rw [hcast, integral_finsetSum _ fun U _ ↦ hint_U U]
    exact Finset.sum_congr rfl fun U _ ↦ hU_eq U
  let F (k : ℕ) : ℝ := ∑ U ∈ (Finset.univ : Finset (Fin (n N))).powersetCard k,
    (P N).real {ω | IsComponentSet (unionGraph (G N · ω)) U}
  have hF_nn (k : ℕ) : 0 ≤ F k := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hIcc_sub : Finset.Icc 2 (n N / 2) ⊆
      (Finset.Icc 2 (K₀ N) ∪ Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β))) ∪
        Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) (n N / 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hsum_union_le (A B : Finset ℕ) :
      ∑ k ∈ A ∪ B, F k ≤ ∑ k ∈ A, F k + ∑ k ∈ B, F k := by
    have hdisj : Disjoint A (B \ A) :=
      Finset.disjoint_left.mpr fun _ hA hB ↦ (Finset.mem_sdiff.mp hB).2 hA
    calc ∑ k ∈ A ∪ B, F k
        = ∑ k ∈ A ∪ (B \ A), F k := by rw [Finset.union_sdiff_self_eq_union]
      _ = ∑ k ∈ A, F k + ∑ k ∈ B \ A, F k := Finset.sum_union hdisj
      _ ≤ ∑ k ∈ A, F k + ∑ k ∈ B, F k :=
            add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              fun _ _ _ ↦ hF_nn _)
  calc (P N).real {ω | HasMidComponent (unionGraph (G N · ω)) 2}
      ≤ ∑ k ∈ Finset.Icc 2 (n N / 2), F k :=
        hprob_le_sum.trans (Finset.sum_le_sum fun k _ ↦ hk_eq_sum k)
    _ ≤ ∑ k ∈ (Finset.Icc 2 (K₀ N) ∪ Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β))) ∪
          Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) (n N / 2), F k :=
        Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun _ _ _ ↦ hF_nn _
    _ ≤ (∑ k ∈ Finset.Icc 2 (K₀ N) ∪ Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β)), F k) +
          ∑ k ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) (n N / 2), F k :=
        hsum_union_le _ _
    _ ≤ (∑ k ∈ Finset.Icc 2 (K₀ N), F k) +
          (∑ k ∈ Finset.Icc (K₀ N + 1) (Nat.floor ((n N : ℝ) ^ β)), F k) +
          ∑ k ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) (n N / 2), F k :=
        add_le_add (hsum_union_le _ _) le_rfl

/-- **Vanishing of intermediate connected components** assuming `λ_N(0)` either converges or
diverges to `-∞`. -/
theorem lemma1G_of_tendsto_or_atBot {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hm_le : ∀ᶠ N in atTop, (m N : ℝ) ≤ c₁ * n N * Real.log (n N))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hlam : (∃ c : ℝ, Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop (𝓝 c)) ∨
      Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω | HasMidComponent (unionGraph (G N · ω)) 2}) atTop (𝓝 0) := by
  rcases hlam with ⟨c, hc⟩ | hbot
  · exact lemma1G hc₁ hn hm hm_le (hc.eventually (Iic_mem_nhds (by linarith : c < c + 1)))
      hIndep hSymm hUI hα
  · exact lemma1G hc₁ hn hm hm_le (hbot.eventually_le_atBot 0) hIndep hSymm hUI hα

end Lemma1G

/-! ### 3. Theorem 1: Connectivity Threshold Regimes -/

section Theorem1

private lemma tendsto_m_of_div_atTop {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop) :
    Tendsto m atTop atTop := by
  have hnR : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hmR : Tendsto (fun N ↦ (m N : ℝ)) atTop atTop := by
    have hmul : Tendsto (fun N ↦ ((m N : ℝ) / n N) * (n N : ℝ)) atTop atTop :=
      hm_div.atTop_mul_atTop₀ hnR
    refine hmul.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with N hn1
    have hn_ne : (n N : ℝ) ≠ 0 := by exact_mod_cast (by omega : n N ≠ 0)
    exact div_mul_cancel₀ _ hn_ne
  exact tendsto_natCast_atTop_iff.mp hmR

private lemma exists_const_mul_log_le_of_isBigO {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N))) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ N in atTop, (m N : ℝ) ≤ c₁ * n N * Real.log (n N) := by
  obtain ⟨c₁, hc₁, hcm⟩ := Asymptotics.isBigO_iff'.mp hmO
  refine ⟨c₁, hc₁, ?_⟩
  filter_upwards [hcm, hn.eventually_ge_atTop 2] with N hN hn2
  have hnR : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn2
  have hlog_nn : 0 ≤ Real.log (n N) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by linarith) hlog_nn)] at hN
  linarith [show c₁ * ((n N : ℝ) * Real.log (n N)) = c₁ * n N * Real.log (n N) from by ring]

private lemma nullMeasurableSet_unionGraph_pred {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Fin m → Ω → SimpleGraph (Fin n)} (hG : ∀ i, AEMeasurable (G i) P)
    (Q : SimpleGraph (Fin n) → Prop) :
    NullMeasurableSet {ω | Q (unionGraph (G · ω))} P :=
  (aemeasurable_unionGraph hG).nullMeasurableSet_preimage
    (measurableSet_of_simpleGraph {H : SimpleGraph (Fin n) | Q H})

/-- **Supercritical connectivity threshold**: if `λ_N(0) → -∞`, then
`P_N{G_{[n, m]} is connected} → 1`. -/
theorem theorem1_tendsto_one_of_tendsto_atBot {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop (𝓝 1) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hm := tendsto_m_of_div_atTop hn hm_div
  obtain ⟨c₁, hc₁, hm_le⟩ := exists_const_mul_log_le_of_isBigO hn hmO
  have h2 := tendsto_secondMoment_div_n_div_log hG hn hUI
  have hA2 := lemma1G_of_tendsto_or_atBot hc₁ hn hm hm_le hIndep hSymm hUI hα (Or.inr hlam)
  have hIso0 := lemma2_tendsto_one_of_tendsto_atBot hn hm hmO hIndep hSymm h2 hlam
  have hIsoPos : Tendsto (fun N ↦
      (P N).real {ω | 0 < compCountOfSize (unionGraph (G N · ω)) 1}) atTop (𝓝 0) := by
    have heq (N : ℕ) : (P N).real {ω | 0 < compCountOfSize (unionGraph (G N · ω)) 1} =
        1 - (P N).real {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0} := by
      have hnull := nullMeasurableSet_unionGraph_pred (hG N)
        (fun H ↦ compCountOfSize H 1 = 0)
      have hcomp : {ω | 0 < compCountOfSize (unionGraph (G N · ω)) 1} =
          {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0}ᶜ := by
        ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.pos_iff_ne_zero]
      rw [hcomp, measureReal_compl₀ hnull, probReal_univ]
    simp_rw [heq]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hIso0
  have hdisc : Tendsto (fun N ↦
      (P N).real {ω | ¬ (unionGraph (G N · ω)).Connected}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hA2.add hIsoPos)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hn.eventually_ge_atTop 2] with N hn2
    have hcard : 2 ≤ Fintype.card (Fin (n N)) := by simpa using hn2
    have hsub : {ω | ¬ (unionGraph (G N · ω)).Connected} ⊆
        {ω | HasMidComponent (unionGraph (G N · ω)) 2} ∪
          {ω | 0 < compCountOfSize (unionGraph (G N · ω)) 1} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, not_connected_iff_hasMidComponent_one hcard,
        hasMidComponent_one_iff hcard] at hω
      exact hω
    exact (measureReal_mono hsub (measure_ne_top (P N) _)).trans (measureReal_union_le _ _)
  have hconn (N : ℕ) : (P N).real {ω | (unionGraph (G N · ω)).Connected} =
      1 - (P N).real {ω | ¬ (unionGraph (G N · ω)).Connected} := by
    have hnull := nullMeasurableSet_unionGraph_pred (hG N) (fun H ↦ ¬ H.Connected)
    have hcomp : {ω | (unionGraph (G N · ω)).Connected} =
        {ω | ¬ (unionGraph (G N · ω)).Connected}ᶜ := by ext ω; simp
    rw [hcomp, measureReal_compl₀ hnull, probReal_univ]
  simp_rw [hconn]
  simpa only [sub_zero] using tendsto_const_nhds.sub hdisc

/-- **Critical connectivity window**: if `λ_N(0) → c`, then
`P_N{G_{[n, m]} is connected} → exp (-exp c)`. -/
theorem theorem1_tendsto_exp_of_tendsto {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    {c : ℝ} (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop (𝓝 c)) :
    Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop
      (𝓝 (Real.exp (-Real.exp c))) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hm := tendsto_m_of_div_atTop hn hm_div
  obtain ⟨c₁, hc₁, hm_le⟩ := exists_const_mul_log_le_of_isBigO hn hmO
  have h2 := tendsto_secondMoment_div_n_div_log hG hn hUI
  have hA2 := lemma1G_of_tendsto_or_atBot hc₁ hn hm hm_le hIndep hSymm hUI hα (Or.inl ⟨c, hlam⟩)
  have hIso := (lemma2_tendsto_poisson_of_tendsto hn hm hmO hIndep hSymm h2 hlam).2
  have hlower_lim : Tendsto (fun N ↦
      (P N).real {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0} -
      (P N).real {ω | HasMidComponent (unionGraph (G N · ω)) 2}) atTop
      (𝓝 (Real.exp (-Real.exp c))) := by
    simpa only [sub_zero] using hIso.sub hA2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hIso ?_ ?_
  · filter_upwards [hn.eventually_ge_atTop 2] with N hn2
    have hcard : 2 ≤ Fintype.card (Fin (n N)) := by simpa using hn2
    have hsub : {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0} ⊆
        {ω | (unionGraph (G N · ω)).Connected} ∪
          {ω | HasMidComponent (unionGraph (G N · ω)) 2} := by
      intro ω hω
      by_cases hconn : (unionGraph (G N · ω)).Connected
      · exact Or.inl hconn
      · rw [not_connected_iff_hasMidComponent_one hcard, hasMidComponent_one_iff hcard] at hconn
        rcases hconn with hmid | hpos
        · exact Or.inr hmid
        · exfalso; rw [Set.mem_ofPred_eq] at hω; omega
    have hmeas := (measureReal_mono hsub (measure_ne_top (P N) _)).trans (measureReal_union_le _ _)
    linarith
  · filter_upwards [hn.eventually_ge_atTop 2] with N hn2
    have hcard : 2 ≤ Fintype.card (Fin (n N)) := by simpa using hn2
    have hsub : {ω | (unionGraph (G N · ω)).Connected} ⊆
        {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0} := by
      intro ω hω
      rw [Set.mem_ofPred_eq]
      by_contra hne
      have h1 : HasMidComponent (unionGraph (G N · ω)) 1 :=
        (hasMidComponent_one_iff hcard).mpr (Or.inr (Nat.pos_of_ne_zero hne))
      exact (not_connected_iff_hasMidComponent_one hcard).mpr h1 hω
    exact measureReal_mono hsub (measure_ne_top (P N) _)

private lemma theorem1_subcritical_of_isolated {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atTop) :
    Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop (𝓝 0) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hm := tendsto_m_of_div_atTop hn hm_div
  have h2 := tendsto_secondMoment_div_n_div_log hG hn hUI
  have hIso := lemma2_tendsto_zero_of_tendsto_atTop hn hm hmO hIndep hSymm h2 hlam
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hIso
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_ge_atTop 2] with N hn2
  have hcard : 2 ≤ Fintype.card (Fin (n N)) := by simpa using hn2
  have hsub : {ω | (unionGraph (G N · ω)).Connected} ⊆
      {ω | compCountOfSize (unionGraph (G N · ω)) 1 = 0} := by
    intro ω hω
    rw [Set.mem_ofPred_eq]
    by_contra hne
    have h1 : HasMidComponent (unionGraph (G N · ω)) 1 :=
      (hasMidComponent_one_iff hcard).mpr (Or.inr (Nat.pos_of_ne_zero hne))
    exact (not_connected_iff_hasMidComponent_one hcard).mpr h1 hω
  exact measureReal_mono hsub (measure_ne_top (P N) _)

/-- **Full connectivity threshold** combining the supercritical (`λ_N(0) → -∞`), critical
(`λ_N(0) → c`), and subcritical (`λ_N(0) → +∞`) regimes. -/
theorem theorem1 {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop) :
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot →
      Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop (𝓝 1)) ∧
    (∀ c : ℝ, Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop (𝓝 c) →
      Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop
        (𝓝 (Real.exp (-Real.exp c)))) ∧
    (Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atTop →
      Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop (𝓝 0)) :=
  ⟨fun hlam ↦ theorem1_tendsto_one_of_tendsto_atBot hn hm_div hmO hIndep hSymm hUI hα hlam,
   fun _ hlam ↦ theorem1_tendsto_exp_of_tendsto hn hm_div hmO hIndep hSymm hUI hα hlam,
   fun hlam ↦ theorem1_subcritical_of_isolated hn hm_div hmO hIndep hSymm hUI hlam⟩

/-- **Subcritical connectivity threshold**: if `λ_N(0) → +∞`, then
`P_N{G_{[n, m]} is connected} → 0` (stated under the uniform connectivity-threshold
hypotheses; the lower bound on `alphaVal` is not needed in the subcritical regime). -/
theorem theorem1_tendsto_zero_of_tendsto_atTop {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (σ : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap σ) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atTop) :
    Tendsto (fun N ↦ (P N).real {ω | (unionGraph (G N · ω)).Connected}) atTop (𝓝 0) :=
  (theorem1 hn hm_div hmO hIndep hSymm hUI hα).2.2 hlam

end Theorem1

end Papers.arxiv_2602_02166

end
