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
public import Papers.arxiv_2602_02166.CutExpansion.SmallCutBounds
public import Papers.arxiv_2602_02166.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Papers.arxiv_2602_02166.Connectivity.SmallComponents
import Papers.arxiv_2602_02166.Expansion
import Papers.arxiv_2602_02166.IsolatedPoisson

/-!
# Cut-Expansion Lemma (`Lemma \ref{L2.2}`) for Unions of Random Graphs

This module formalizes `Lemma \ref{L2.2}` from Section 2.3 of Mindaugas Bloznelis, *On the strength
of connectedness of unions of random graphs* (`arXiv:2602.02166`), establishing that a connected
union graph `G_{[n, m]}` satisfying `\mathcal{P}_k` has probability `o(1)` of possessing a vertex
cut `S` of size at most `k` that separates a component of size `2 ≤ r ≤ (n - |S|) / 2` when
`\lambda_n(0) → -∞`, and re-exporting `Papers.arxiv_2602_02166.CutExpansion.SmallCutBounds`.

## Main declarations

* **Sub-polynomial and large cut sums**: `tendsto_smallCutSum_zero`, `tendsto_largeCutSum_zero`.
* **Cut-expansion lemma (`Lemma \ref{L2.2}`)**: `lemmaL2_2_connected_of_isBigO`,
  `lemmaL2_2_of_isBigO`, `lemmaL2_2`, `lemmaL2_2_isVertexConnected_one`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 2.3 (`Lemma \ref{L2.2}`, `\ref{2025-07-24+r}`, `Proof of S_1 = o(1)`,
  `Proof of S_2 = o(1)`): `tendsto_smallCutSum_zero`, `tendsto_largeCutSum_zero`,
  `lemmaL2_2_of_isBigO`, `lemmaL2_2`, `lemmaL2_2_isVertexConnected_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics BigOperators Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Binomial and Geometric Tail Helpers -/

section Helpers

private lemma choose_le_exp_rpow_cut {n r : ℕ} {β : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hr_ge : (n : ℝ) ^ β ≤ (r : ℝ)) :
    (n.choose r : ℝ) ≤ Real.exp (2 * (r : ℝ) + (1 - β) * (r : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := hr_pos.le
  have h1 : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (Nat.factorial r : ℝ) :=
    choose_le_pow_div_factorial n r
  have h2 : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ Real.exp (r : ℝ) :=
    Real.pow_div_factorial_le_exp (r : ℝ) hr_nn r
  have h3 : (n : ℝ) / (r : ℝ) ≤ (n : ℝ) ^ (1 - β) := by
    refine (div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hn_pos β) hr_ge).trans_eq ?_
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
  have h4 : ((n : ℝ) / (r : ℝ)) ^ r ≤ Real.exp ((1 - β) * (r : ℝ) * Real.log (n : ℝ)) := by
    calc ((n : ℝ) / (r : ℝ)) ^ r
        ≤ ((n : ℝ) ^ (1 - β)) ^ r := pow_le_pow_left₀ (div_nonneg hn_pos.le hr_nn) h3 r
      _ = (n : ℝ) ^ ((1 - β) * (r : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - β)) r, ← Real.rpow_mul hn_pos.le]
      _ = Real.exp ((1 - β) * (r : ℝ) * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm ((n : ℝ).log)]
  have hsplit : (n : ℝ) ^ r / (Nat.factorial r : ℝ) =
      ((n : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (Nat.factorial r : ℝ)) := by
    rw [div_pow]; field_simp [hr_pos.ne']
  calc (n.choose r : ℝ)
      ≤ ((n : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (Nat.factorial r : ℝ)) := h1.trans_eq hsplit
    _ ≤ Real.exp ((1 - β) * (r : ℝ) * Real.log (n : ℝ)) * Real.exp (r : ℝ) :=
        mul_le_mul h4 h2 (div_nonneg (pow_nonneg hr_nn r) (Nat.cast_nonneg _))
          (Real.exp_pos _).le
    _ = Real.exp ((r : ℝ) + (1 - β) * (r : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2 * (r : ℝ) + (1 - β) * (r : ℝ) * Real.log (n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)

private lemma sum_Icc_pow_le_geom_cut {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a b : ℕ) :
    ∑ r ∈ Finset.Icc a b, q ^ r ≤ q ^ a / (1 - q) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hq0 a) (by linarith)
  · have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have hshift : ∑ j ∈ Finset.range (b + 1 - a), q ^ (a + j) =
        q ^ a * ∑ j ∈ Finset.range (b + 1 - a), q ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ pow_add q a j
    have h1q : 0 < 1 - q := by linarith
    have hgeom : ∑ j ∈ Finset.range (b + 1 - a), q ^ j ≤ 1 / (1 - q) := by
      rw [le_div_iff₀ h1q, geom_sum_mul_neg]
      have : 0 ≤ q ^ (b + 1 - a) := pow_nonneg hq0 _
      linarith
    rw [hshift]
    exact (mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq0 a)).trans_eq (by ring)

private lemma exists_const_mul_log_le_of_isBigO_cut {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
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

private lemma tendsto_log_pow_div_n_zero {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun N ↦ Real.log (n N) ^ p / (n N : ℝ)) atTop (𝓝 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hinv_pos : 0 < 1 / (p : ℝ) := div_pos one_pos hp_pos
  have hnR : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h1 : Tendsto (fun N ↦ Real.log (n N) / (n N : ℝ) ^ (1 / (p : ℝ))) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hinv_pos).tendsto_div_nhds_zero.comp hnR
  have hpow : Tendsto (fun N ↦ (Real.log (n N) / (n N : ℝ) ^ (1 / (p : ℝ))) ^ p) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : p ≠ 0)] using h1.pow p
  refine hpow.congr' ?_
  filter_upwards [hn.eventually_ge_atTop 1] with N hn1
  have hn_pos : (0 : ℝ) < (n N : ℝ) := Nat.cast_pos.mpr hn1
  rw [div_pow, ← Real.rpow_natCast ((n N : ℝ) ^ (1 / (p : ℝ))) p,
    ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

private lemma prod_probReal_not_connectsSets_disjoint_le {n m : ℕ} (hn2 : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Fin m → Ω → SimpleGraph (Fin n)} (hIndep : iIndepFun G P)
    (hSymm : ∀ i (π : Equiv.Perm (Fin n)), IdentDistrib (fun ω ↦ (G i ω).comap π) (G i) P P)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    P.real {ω | ¬ ConnectsSets (unionGraph (G · ω)) (A : Set (Fin n)) (B : Set (Fin n))} ≤
      Real.exp (-2 * alphaVal n m P G * ((A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        (m : ℝ)) := by
  let E : Set (SimpleGraph (Fin n)) :=
    {H | ¬ ConnectsSets H (A : Set (Fin n)) (B : Set (Fin n))}
  have hev : {ω | ¬ ConnectsSets (unionGraph (G · ω)) (A : Set (Fin n)) (B : Set (Fin n))} =
      ⋂ i : Fin m, {ω | G i ω ∈ E} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, E, connectsSets_unionGraph_iff, not_exists]
  have hmeas_i (i : Fin m) :
      MeasurableSet[(inferInstance : MeasurableSpace (SimpleGraph (Fin n))).comap (G i)]
        {ω | G i ω ∈ E} :=
    ⟨E, measurableSet_of_simpleGraph E, rfl⟩
  have hprod : P.real {ω | ¬ ConnectsSets (unionGraph (G · ω))
      (A : Set (Fin n)) (B : Set (Fin n))} =
      ∏ i : Fin m, P.real {ω | G i ω ∈ E} := by
    rw [hev, measureReal_def, hIndep.meas_iInter hmeas_i, ENNReal.toReal_prod]
    rfl
  rw [hprod]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hterm (i : Fin m) : P.real {ω | G i ω ∈ E} ≤
        Real.exp (-(2 * ((A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
          P.real {ω | 0 < nonIsolatedCount (G i ω)})) := by
      have hG : AEMeasurable (G i) P := (hSymm i (Equiv.refl _)).aemeasurable_snd
      have hnull : NullMeasurableSet {ω | ConnectsSets (G i ω)
          (A : Set (Fin n)) (B : Set (Fin n))} P :=
        hG.nullMeasurableSet_preimage (measurableSet_of_simpleGraph
          {H : SimpleGraph (Fin n) | ConnectsSets H (A : Set (Fin n)) (B : Set (Fin n))})
      have hcompl : P.real {ω | G i ω ∈ E} =
          1 - P.real {ω | ConnectsSets (G i ω) (A : Set (Fin n)) (B : Set (Fin n))} := by
        rw [show {ω | G i ω ∈ E} =
            {ω | ConnectsSets (G i ω) (A : Set (Fin n)) (B : Set (Fin n))}ᶜ from by ext; simp [E],
          measureReal_compl₀ hnull, probReal_univ]
      have hlow := probReal_connectsSets_ge_singleEdge_disjoint hn2 (hSymm i) hAB
      exact (by linarith : P.real {ω | G i ω ∈ E} ≤ _ + 1).trans (Real.add_one_le_exp _)
    calc ∏ i : Fin m, P.real {ω | G i ω ∈ E}
        ≤ ∏ i : Fin m, Real.exp (-(2 * ((A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
            P.real {ω | 0 < nonIsolatedCount (G i ω)})) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ hterm i
      _ = Real.exp (∑ i : Fin m, -(2 * ((A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
            P.real {ω | 0 < nonIsolatedCount (G i ω)})) := (Real.exp_sum _ _).symm
      _ = Real.exp (-2 * alphaVal n m P G *
            ((A.card : ℝ) * (B.card : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * (m : ℝ)) := by
          congr 1; simp_rw [← neg_mul, ← Finset.mul_sum, alphaVal_def]
          field_simp [hm_ne]

private lemma connected_of_isVertexConnected_one {n : ℕ} {H : SimpleGraph (Fin n)}
    (h : H.IsVertexConnected 1) : H.Connected := by
  obtain ⟨hcard, hpre⟩ := SimpleGraph.isVertexConnected_iff.mp h
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hcard
  have hn2 : 1 + 1 ≤ n := by exact_mod_cast hcard
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hp0 := hpre (s := (∅ : Set (Fin n))) (by simp)
  exact { preconnected := fun u v ↦
            (hp0 ⟨u, by simp⟩ ⟨v, by simp⟩).map (SimpleGraph.Embedding.induce _).toHom
          nonempty := hne }

end Helpers

/-! ### 2. Small-Cut and Large-Cut Sums (`S_1 → 0` and `S_2 → 0`) -/

section CutSums

/-- Vanishing of the small-cut sum `S_1` over `1 ≤ s ≤ k` and `2 ≤ r ≤ ⌊n^β⌋₊` when
`λ_N(0) → -∞`, `m / n → ∞`, `m = O(n log n)`, and `momentVal (k + 2)` is bounded. -/
theorem tendsto_smallCutSum_zero {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {k : ℕ} (hk : 1 ≤ k)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hmom : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ momentVal (n N) (m N) (P N) (G N) (k + 2)))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N ↦ ∑ s ∈ Finset.Icc 1 k,
      ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
        ∑ r ∈ Finset.Icc 2 (Nat.floor ((n N : ℝ) ^ β)),
          ∑ U ∈ (Finset.univ \ S).powersetCard r,
            (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U}) atTop (𝓝 0) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hUI : UniformlyIntegrableXLogX n m P G :=
    uniformlyIntegrableXLogX_of_momentVal_bdd hG (by omega : 2 ≤ k + 2) hmom
  obtain ⟨c₁, hc₁, hm_le⟩ := exists_const_mul_log_le_of_isBigO_cut hn hmO
  obtain ⟨M₁, hM₁_ev⟩ := hmom
  let M₀ : ℝ := max M₁ 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right M₁ 1
  have hmom_ev : ∀ᶠ N in atTop, momentVal (n N) (m N) (P N) (G N) (k + 2) ≤ M₀ :=
    (eventually_map.mp hM₁_ev).mono fun _ hN ↦ hN.trans (le_max_left M₁ 1)
  have h1β : 0 < 1 - β := by linarith [(Set.mem_Ioo.mp hβ).2]
  have hnR : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hpow1β : Tendsto (fun N ↦ (n N : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop h1β).comp hnR
  have hlog_div : Tendsto (fun N ↦ Real.log (n N) ^ 1 / (n N : ℝ)) atTop (𝓝 0) :=
    tendsto_log_pow_div_n_zero hn le_rfl
  have hlog_div_lt : ∀ᶠ N in atTop,
      ((k + 1 : ℝ) * c₁ * M₀) * (Real.log (n N) / ((n N : ℝ) - 1)) ≤ 1 := by
    have hden_ev : Tendsto (fun N ↦ Real.log (n N) / ((n N : ℝ) - 1)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hlog_div) ?_ ?_
      · filter_upwards [hn.eventually_ge_atTop 2] with N hn2
        have hnR2 : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn2
        exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
      · filter_upwards [hn.eventually_ge_atTop 2] with N hn2
        have hnR2 : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn2
        have hlog0 : 0 ≤ Real.log (n N) := Real.log_nonneg (by linarith)
        rw [pow_one, mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    have hmul0 : Tendsto (fun N ↦ ((k + 1 : ℝ) * c₁ * M₀) * (Real.log (n N) / ((n N : ℝ) - 1)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := (k + 1 : ℝ) * c₁ * M₀)).mul hden_ev
    exact hmul0.eventually (Iic_mem_nhds zero_lt_one)
  let f : ℕ → ℝ := fun r ↦ (r : ℝ) ^ (k + 2) * (Real.exp (-1)) ^ r
  have hf_sum : Summable f :=
    summable_pow_mul_geometric_of_norm_lt_one (k + 2) (by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (by norm_num))
  have hf_nn (r : ℕ) : 0 ≤ f r :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg r) _) (pow_nonneg (Real.exp_pos _).le r)
  let C_k : ℝ := ((k : ℝ) * (k + 1) * (k : ℝ) ^ k) * M₀ ^ (k + 1)
  have hC_k_nn : 0 ≤ C_k := by positivity
  let S_inf : ℝ := ∑' r : ℕ, f r
  have hS_inf_nn : 0 ≤ S_inf := tsum_nonneg hf_nn
  have hupper_lim : Tendsto (fun N ↦ (k : ℝ) * C_k * S_inf * c₁ ^ (k + 1) *
      (Real.log (n N) ^ (k + 1) / (n N : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (k : ℝ) * C_k * S_inf * c₁ ^ (k + 1))).mul
        (tendsto_log_pow_div_n_zero hn (by omega : 1 ≤ k + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_ge_atTop (max 10 (k + 2)), hm_div.eventually_ge_atTop 1, hm_le,
    hmom_ev, etaR_expectation_le hG hn hUI hβ, hpow1β.eventually_ge_atTop 10, hlog_div_lt,
    hlam.eventually_le_atBot (-(2 * c₁ + 4))] with
    N hn_ge hmn1 hmN hmomN hetaN hpow10 hlogN hlamN
  have hn10 : 10 ≤ n N := (le_max_left 10 (k + 2)).trans hn_ge
  have hkn : k + 2 ≤ n N := (le_max_right 10 (k + 2)).trans hn_ge
  have hn10R : (10 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn10
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by linarith
  have hm1 : 1 ≤ m N := by
    have : (1 : ℝ) ≤ (m N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hmn1 hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at this
      linarith
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m N : ℝ) := Nat.cast_pos.mpr hm1
  have hX2_le : secondMomentVal (n N) (m N) (P N) (G N) ≤ M₀ :=
    (secondMomentVal_le_momentVal (hG N) (by omega : 2 ≤ k + 2)).trans hmomN
  have hmn_le_log : (m N : ℝ) / n N ≤ c₁ * Real.log (n N) := by
    rw [div_le_iff₀ hn_pos]; linarith [hmN]
  have hs_bound : ∀ s ∈ Finset.Icc 1 k,
      ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
        ∑ r ∈ Finset.Icc 2 (Nat.floor ((n N : ℝ) ^ β)),
          ∑ U ∈ (Finset.univ \ S).powersetCard r,
            (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U} ≤
      C_k * S_inf * c₁ ^ (k + 1) * (Real.log (n N) ^ (k + 1) / (n N : ℝ)) := by
    intro s hs
    obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
    have hXs2_le : momentVal (n N) (m N) (P N) (G N) (s + 2) ≤ M₀ :=
      (momentVal_mono (hG N) (by omega) (by omega : s + 2 ≤ k + 2)).trans hmomN
    have hS_bound : ∀ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
        ∑ r ∈ Finset.Icc 2 (Nat.floor ((n N : ℝ) ^ β)),
          ∑ U ∈ (Finset.univ \ S).powersetCard r,
            (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U} ≤
        C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) * S_inf := by
      intro S hS_mem
      have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS_mem).2
      have hr_bound : ∀ r ∈ Finset.Icc 2 (Nat.floor ((n N : ℝ) ^ β)),
          ∑ U ∈ (Finset.univ \ S).powersetCard r,
            (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U} ≤
          C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) * f r := by
        intro r hr
        obtain ⟨hr2, hrfl⟩ := Finset.mem_Icc.mp hr
        have hr_rpow : (r : ℝ) ≤ (n N : ℝ) ^ β :=
          (Nat.cast_le.mpr hrfl).trans (Nat.floor_le (Real.rpow_nonneg hn_pos.le β))
        have hr10 : 10 * r ≤ n N := by
          have h1 : 10 * (r : ℝ) ≤ 10 * (n N : ℝ) ^ β :=
            mul_le_mul_of_nonneg_left hr_rpow (by norm_num)
          have h2 : 10 * (n N : ℝ) ^ β ≤ (n N : ℝ) := by
            have := mul_le_mul_of_nonneg_right hpow10 (Real.rpow_pos_of_pos hn_pos β).le
            rwa [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one] at this
          exact_mod_cast h1.trans h2
        let Q : ℝ := Real.exp (-(r : ℝ) * ((m N : ℝ) / n N) *
          kappaVal (n N) (m N) (P N) (G N) + (2 * c₁ + 3) * (r : ℝ))
        have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
        have hU_term : ∀ U ∈ (Finset.univ \ S).powersetCard r,
            (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U} ≤
              C_k * Q * ((r : ℝ) ^ (s + 2) / (n N : ℝ) ^ (s + 1)) *
                ((m N : ℝ) / n N) ^ (s + 1) := by
          intro U hU_mem
          obtain ⟨hUS_sub, hU_card⟩ := Finset.mem_powersetCard.mp hU_mem
          have hSU : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU ↦
            (Finset.mem_sdiff.mp (hUS_sub hxU)).2 hxS
          refine minCutPred_probReal_le hk hs1 hsk hr2 hkn hm1 (hIndep N) (hSymm N)
            hSU hS_card hU_card hM₀_ge1 hQ0 hX2_le hXs2_le hmn1 (fun H hHcard ↦ ?_)
          refine (noCross_prod_bound hn10 (by omega) hr10 (hSymm N) hSU hS_card hU_card H).trans
            (Real.exp_le_exp.mpr ?_)
          have hA_le : ((r : ℝ) / n N) *
              ∑ i ∈ Finset.univ \ H, ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤
              2 * (r : ℝ) := by
            have hpt_i (i : Fin (m N)) : ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤
                (n N : ℝ) / (k + 1 : ℝ) + ((k + 1 : ℝ) / (4 * (n N : ℝ))) *
                  ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) := by
              have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
              have hg_int : Integrable (fun ω ↦ (n N : ℝ) / (k + 1 : ℝ) +
                  ((k + 1 : ℝ) / (4 * (n N : ℝ))) *
                    (nonIsolatedCount (G N i ω) : ℝ) ^ 2) (P N) :=
                (integrable_const _).add
                  ((integrable_of_aemeasurable_simpleGraph (hG N i)
                    fun K ↦ (nonIsolatedCount K : ℝ) ^ 2).const_mul _)
              have hmono := integral_mono
                (integrable_of_aemeasurable_simpleGraph (hG N i)
                  fun K ↦ (nonIsolatedCount K : ℝ))
                hg_int fun ω ↦ by
                  dsimp only
                  set X : ℝ := (nonIsolatedCount (G N i ω) : ℝ)
                  have hpos4 : (0 : ℝ) < 4 * (n N : ℝ) * (k + 1 : ℝ) := by positivity
                  have hsq : 0 ≤ ((k + 1 : ℝ) * X - 2 * (n N : ℝ)) ^ 2 := sq_nonneg _
                  have h2 : 4 * (n N : ℝ) * (k + 1 : ℝ) *
                      ((n N : ℝ) / (k + 1 : ℝ) + ((k + 1 : ℝ) / (4 * (n N : ℝ))) * X ^ 2 - X) =
                      ((k + 1 : ℝ) * X - 2 * (n N : ℝ)) ^ 2 := by
                    field_simp [hn_pos.ne', hk1_pos.ne']; ring
                  nlinarith
              change _ ≤ ∫ ω, ((n N : ℝ) / (k + 1 : ℝ) + ((k + 1 : ℝ) / (4 * (n N : ℝ))) *
                (nonIsolatedCount (G N i ω) : ℝ) ^ 2) ∂(P N) at hmono
              rwa [integral_add (integrable_const _)
                ((integrable_of_aemeasurable_simpleGraph (hG N i)
                  fun K ↦ (nonIsolatedCount K : ℝ) ^ 2).const_mul _),
                integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul] at hmono
            have hsum_Hc : ∑ i ∈ Finset.univ \ H, ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤
                (n N : ℝ) + ((k + 1 : ℝ) / (4 * (n N : ℝ))) * ((m N : ℝ) * M₀) := by
              have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ \ H) ↦ hpt_i i
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
              have hcard_R : ((Finset.univ \ H).card : ℝ) ≤ (k + 1 : ℝ) := by
                exact_mod_cast hHcard
              have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
              have hterm1 : ((Finset.univ \ H).card : ℝ) * ((n N : ℝ) / (k + 1 : ℝ)) ≤
                  (n N : ℝ) :=
                (mul_le_mul_of_nonneg_right hcard_R (by positivity)).trans_eq
                  (by field_simp [hk1_pos.ne'])
              have hsum_X2 : ∑ i ∈ Finset.univ \ H,
                    ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) ≤ (m N : ℝ) * M₀ := by
                have hs_all := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ \ H) fun i ↦
                  show 0 ≤ ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) from
                    integral_nonneg fun _ ↦ sq_nonneg _
                rw [show ∑ i : Fin (m N), ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ^ 2 ∂(P N) =
                    (m N : ℝ) * secondMomentVal (n N) (m N) (P N) (G N) from by
                  rw [secondMomentVal_def, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]]
                  at hs_all
                exact hs_all.trans (mul_le_mul_of_nonneg_left hX2_le hm_pos.le)
              have hterm2 := mul_le_mul_of_nonneg_left hsum_X2
                (show 0 ≤ (k + 1 : ℝ) / (4 * (n N : ℝ)) by positivity)
              linarith
            have hbound_m : ((k + 1 : ℝ) / (4 * (n N : ℝ))) * ((m N : ℝ) * M₀) ≤ (n N : ℝ) := by
              have h1 : ((k + 1 : ℝ) * c₁ * M₀) * (Real.log (n N) / (n N : ℝ)) ≤ 1 := by
                refine le_trans ?_ hlogN
                have hlog0 : 0 ≤ Real.log (n N) := Real.log_nonneg (by linarith)
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left hlog0 hn1_pos (by linarith)) (by positivity)
              have hm_mul := mul_le_mul_of_nonneg_left hmN (show 0 ≤ (k + 1 : ℝ) * M₀ by positivity)
              have hdiv4 : ((k + 1 : ℝ) / (4 * (n N : ℝ))) * ((m N : ℝ) * M₀) ≤
                  (n N : ℝ) * (((k + 1 : ℝ) * c₁ * M₀) * (Real.log (n N) / (n N : ℝ))) := by
                rw [show ((k + 1 : ℝ) / (4 * (n N : ℝ))) * ((m N : ℝ) * M₀) =
                    ((k + 1 : ℝ) * M₀ * (m N : ℝ)) / (4 * (n N : ℝ)) by ring,
                  div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n N : ℝ))]
                have htarget : ((n N : ℝ) * (((k + 1 : ℝ) * c₁ * M₀) *
                    (Real.log (n N) / (n N : ℝ)))) * (4 * (n N : ℝ)) =
                    4 * ((k + 1 : ℝ) * M₀ * (c₁ * (n N : ℝ) * Real.log (n N))) := by
                  field_simp [hn_pos.ne']
                rw [htarget]
                have hnn : 0 ≤ (k + 1 : ℝ) * M₀ * (m N : ℝ) := by positivity
                linarith
              exact hdiv4.trans (mul_le_of_le_one_right hn_pos.le h1)
            have hsum_2n : ∑ i ∈ Finset.univ \ H,
                ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤ 2 * (n N : ℝ) := by linarith
            calc ((r : ℝ) / n N) * ∑ i ∈ Finset.univ \ H,
                    ∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)
                ≤ ((r : ℝ) / n N) * (2 * (n N : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsum_2n (by positivity)
              _ = 2 * (r : ℝ) := by field_simp [hn_pos.ne']
          have hB_le : ((r : ℝ) / n N) *
              ∑ i : Fin (m N), ∫ ω, etaR (n N) r (nonIsolatedCount (G N i ω) : ℝ) ∂(P N) ≤
              2 * c₁ * (r : ℝ) := by
            have hη := mul_le_mul_of_nonneg_left (hetaN r (by omega) hr_rpow) hm_pos.le
            rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hη
            have hlog_pos : 0 < Real.log (n N) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < n N))
            calc ((r : ℝ) / n N) * ∑ i : Fin (m N),
                    ∫ ω, etaR (n N) r (nonIsolatedCount (G N i ω) : ℝ) ∂(P N)
                ≤ ((r : ℝ) / n N) * ((m N : ℝ) * (2 / Real.log (n N))) :=
                  mul_le_mul_of_nonneg_left hη (by positivity)
              _ = 2 * (r : ℝ) * (((m N : ℝ) / n N) / Real.log (n N)) := by ring
              _ ≤ 2 * (r : ℝ) * c₁ :=
                  mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog_pos).mpr hmn_le_log) (by positivity)
              _ = 2 * c₁ * (r : ℝ) := by ring
          have hC_le : ((r : ℝ) * s / ((n N : ℝ) * ((n N : ℝ) - 1))) *
              ((m N : ℝ) * secondMomentVal (n N) (m N) (P N) (G N)) ≤ (r : ℝ) := by
            have hs_le : (s : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : s ≤ k + 1)
            have h1 : ((r : ℝ) * s / ((n N : ℝ) * ((n N : ℝ) - 1))) *
                  ((m N : ℝ) * secondMomentVal (n N) (m N) (P N) (G N)) ≤
                (r : ℝ) * (((k + 1 : ℝ) * c₁ * M₀) * (Real.log (n N) / ((n N : ℝ) - 1))) := by
              have hnum : (s : ℝ) * ((m N : ℝ) * secondMomentVal (n N) (m N) (P N) (G N)) ≤
                  (k + 1 : ℝ) * ((c₁ * (n N : ℝ) * Real.log (n N)) * M₀) :=
                mul_le_mul hs_le (mul_le_mul hmN hX2_le (secondMomentVal_nonneg _ _ _ _)
                  (by positivity)) (mul_nonneg (Nat.cast_nonneg _)
                  (secondMomentVal_nonneg _ _ _ _)) (by positivity)
              calc ((r : ℝ) * s / ((n N : ℝ) * ((n N : ℝ) - 1))) *
                      ((m N : ℝ) * secondMomentVal (n N) (m N) (P N) (G N))
                  = ((r : ℝ) / ((n N : ℝ) * ((n N : ℝ) - 1))) *
                      ((s : ℝ) * ((m N : ℝ) * secondMomentVal (n N) (m N) (P N) (G N))) := by ring
                _ ≤ ((r : ℝ) / ((n N : ℝ) * ((n N : ℝ) - 1))) *
                      ((k + 1 : ℝ) * ((c₁ * (n N : ℝ) * Real.log (n N)) * M₀)) :=
                    mul_le_mul_of_nonneg_left hnum (div_nonneg (Nat.cast_nonneg r)
                      (mul_nonneg hn_pos.le hn1_pos.le))
                _ = (r : ℝ) * (((k + 1 : ℝ) * c₁ * M₀) *
                      (Real.log (n N) / ((n N : ℝ) - 1))) := by
                    field_simp [hn_pos.ne', hn1_pos.ne']
            exact h1.trans (mul_le_of_le_one_right (Nat.cast_nonneg r) hlogN)
          linarith
        have hcard_U : (((Finset.univ \ S).powersetCard r).card : ℝ) ≤
            (n N : ℝ) ^ r / (Nat.factorial r : ℝ) := by
          rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
            Finset.card_univ, Fintype.card_fin, hS_card]
          have hch_mono : ((n N - s).choose r : ℝ) ≤ ((n N).choose r : ℝ) := by
            exact_mod_cast Nat.choose_le_choose r (Nat.sub_le (n N) s)
          exact hch_mono.trans (choose_le_pow_div_factorial (n N) r)
        have hnQ_le : (n N : ℝ) ^ r * Q ≤ (Real.exp (-1)) ^ r := by
          have hn_pow : (n N : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log (n N)) := by
            conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
          rw [hn_pow, ← Real.exp_add, show (Real.exp (-1)) ^ r = Real.exp ((r : ℝ) * (-1)) by
            rw [← Real.exp_nat_mul, mul_comm]]
          refine Real.exp_le_exp.mpr ?_
          have hident : (r : ℝ) * Real.log (n N) +
              (-(r : ℝ) * ((m N : ℝ) / n N) * kappaVal (n N) (m N) (P N) (G N) +
                (2 * c₁ + 3) * (r : ℝ)) =
              (r : ℝ) * (lambdaVal (n N) (m N) (P N) (G N) 0 + (2 * c₁ + 3)) := by
            rw [lambdaVal_def, Nat.cast_zero, zero_mul, add_zero]; ring
          rw [hident]
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)
        have hr_pow : (r : ℝ) ^ (s + 2) / (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ (k + 2) := by
          have h1 : (r : ℝ) ^ (s + 2) ≤ (r : ℝ) ^ (k + 2) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) (by omega)
          have hfac1 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
          exact (div_le_self (pow_nonneg (Nat.cast_nonneg r) _) hfac1).trans h1
        calc ∑ U ∈ (Finset.univ \ S).powersetCard r,
                (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U}
            ≤ ∑ _ ∈ (Finset.univ \ S).powersetCard r,
                C_k * Q * ((r : ℝ) ^ (s + 2) / (n N : ℝ) ^ (s + 1)) *
                  ((m N : ℝ) / n N) ^ (s + 1) :=
              Finset.sum_le_sum hU_term
          _ = (((Finset.univ \ S).powersetCard r).card : ℝ) *
                (C_k * Q * ((r : ℝ) ^ (s + 2) / (n N : ℝ) ^ (s + 1)) *
                  ((m N : ℝ) / n N) ^ (s + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n N : ℝ) ^ r / (Nat.factorial r : ℝ)) *
                (C_k * Q * ((r : ℝ) ^ (s + 2) / (n N : ℝ) ^ (s + 1)) *
                  ((m N : ℝ) / n N) ^ (s + 1)) :=
              mul_le_mul_of_nonneg_right hcard_U (by positivity)
          _ = C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) *
                (((r : ℝ) ^ (s + 2) / (Nat.factorial r : ℝ)) * ((n N : ℝ) ^ r * Q)) := by ring
          _ ≤ C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) * f r := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hr_pow hnQ_le (mul_nonneg (pow_nonneg hn_pos.le r) hQ0)
                (pow_nonneg (Nat.cast_nonneg r) _)
      calc ∑ r ∈ Finset.Icc 2 (Nat.floor ((n N : ℝ) ^ β)),
              ∑ U ∈ (Finset.univ \ S).powersetCard r,
                (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U}
          ≤ ∑ r ∈ Finset.Icc 2 (Nat.floor ((n N : ℝ) ^ β)),
              C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) * f r :=
            Finset.sum_le_sum hr_bound
        _ = C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) *
              ∑ r ∈ Finset.Icc 2 (Nat.floor ((n N : ℝ) ^ β)), f r := by
            rw [← Finset.mul_sum]
        _ ≤ C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) * S_inf :=
            mul_le_mul_of_nonneg_left (hf_sum.sum_le_tsum _ fun r _ ↦ hf_nn r) (by positivity)
    have hcard_S : (((Finset.univ : Finset (Fin (n N))).powersetCard s).card : ℝ) ≤
        (n N : ℝ) ^ s := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_le_pow (n N) s
    have hmn_pow : ((m N : ℝ) / n N) ^ (s + 1) ≤ c₁ ^ (k + 1) * Real.log (n N) ^ (k + 1) := by
      have h1 : ((m N : ℝ) / n N) ^ (s + 1) ≤ ((m N : ℝ) / n N) ^ (k + 1) :=
        pow_le_pow_right₀ hmn1 (by omega)
      have h2 : ((m N : ℝ) / n N) ^ (k + 1) ≤ (c₁ * Real.log (n N)) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) hmn_le_log (k + 1)
      exact h1.trans (h2.trans_eq (mul_pow c₁ (Real.log (n N)) (k + 1)))
    calc ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
            ∑ r ∈ Finset.Icc 2 (Nat.floor ((n N : ℝ) ^ β)),
              ∑ U ∈ (Finset.univ \ S).powersetCard r,
                (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U}
        ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
            C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) * S_inf :=
          Finset.sum_le_sum hS_bound
      _ = (((Finset.univ : Finset (Fin (n N))).powersetCard s).card : ℝ) *
            (C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) * S_inf) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n N : ℝ) ^ s *
            (C_k * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ) ^ (s + 1)) * S_inf) :=
          mul_le_mul_of_nonneg_right hcard_S (by positivity)
      _ = C_k * S_inf * (((m N : ℝ) / n N) ^ (s + 1) / (n N : ℝ)) := by
          rw [pow_succ (n N : ℝ) s]; field_simp [hn_pos.ne']
      _ ≤ C_k * S_inf * ((c₁ ^ (k + 1) * Real.log (n N) ^ (k + 1)) / (n N : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmn_pow hn_pos.le) (by positivity)
      _ = C_k * S_inf * c₁ ^ (k + 1) * (Real.log (n N) ^ (k + 1) / (n N : ℝ)) := by ring
  calc ∑ s ∈ Finset.Icc 1 k,
          ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
            ∑ r ∈ Finset.Icc 2 (Nat.floor ((n N : ℝ) ^ β)),
              ∑ U ∈ (Finset.univ \ S).powersetCard r,
                (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U}
      ≤ ∑ _ ∈ Finset.Icc 1 k,
          C_k * S_inf * c₁ ^ (k + 1) * (Real.log (n N) ^ (k + 1) / (n N : ℝ)) :=
        Finset.sum_le_sum hs_bound
    _ = (k : ℝ) * C_k * S_inf * c₁ ^ (k + 1) *
          (Real.log (n N) ^ (k + 1) / (n N : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]; ring

/-- Existence of an exponent `β ∈ (0, 1)` for which the large-cut sum `S_2` over `1 ≤ s ≤ k` and
`⌊n^β⌋₊ + 1 ≤ r ≤ (n - s) / 2` tends to `0` when `λ_N(0) → -∞`, `0 < liminf α_N`, and
`UniformlyIntegrableXLogX` holds. -/
theorem tendsto_largeCutSum_zero {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (k : ℕ) (hn : Tendsto n atTop atTop)
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hUI : UniformlyIntegrableXLogX n m P G)
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun N ↦ ∑ s ∈ Finset.Icc 1 k,
        ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
          ∑ r ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) ((n N - s) / 2),
            ∑ U ∈ (Finset.univ \ S).powersetCard r,
              (P N).real {ω | ¬ ConnectsSets (unionGraph (G N · ω))
                (U : Set (Fin (n N)))
                ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ}) atTop (𝓝 0) := by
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
    linarith [kappaVal_ge_two_mul_alphaVal (hG N₀), hκ₀.2]
  have hk₁_pos : 0 < k₁ := by linarith
  let β : ℝ := 1 - a₀ / (4 * k₁)
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp only [β]
      have : a₀ / (4 * k₁) < 1 / 8 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 8)]; linarith
      linarith
    · dsimp only [β]
      have : 0 < a₀ / (4 * k₁) := div_pos ha₀_pos (by linarith)
      linarith
  refine ⟨β, hβ_mem, ?_⟩
  have hβ_pos : 0 < β := hβ_mem.1
  have hnR : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hrpow_top : Tendsto (fun N ↦ (n N : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ_pos).comp hnR
  have hlog_top : Tendsto (fun N ↦ Real.log (n N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnR
  have hklog_rpow : ∀ᶠ N in atTop, (k : ℝ) * Real.log (n N) ≤ (n N : ℝ) ^ β := by
    have hdiv0 : Tendsto (fun N ↦ ((k : ℝ) * Real.log (n N)) / (n N : ℝ) ^ β) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_div_assoc, mul_zero] using
        (tendsto_const_nhds (x := (k : ℝ))).mul
          ((isLittleO_log_rpow_atTop hβ_pos).tendsto_div_nhds_zero.comp hnR)
    filter_upwards [hdiv0.eventually (Iic_mem_nhds zero_lt_one), hn.eventually_ge_atTop 1]
      with N hle hn1
    have hrp_pos : 0 < (n N : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) β
    exact (div_le_iff₀ hrp_pos).mp hle |>.trans_eq (one_mul _)
  let q : ℝ := Real.exp (-1)
  have hq0 : 0 < q := Real.exp_pos (-1)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hK₁_top : Tendsto (fun N ↦ Nat.floor ((n N : ℝ) ^ β) + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hrpow_top.eventually_ge_atTop (M : ℝ))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    exact_mod_cast ((hN₀ N hN).trans_lt (Nat.lt_floor_add_one ((n N : ℝ) ^ β))).le
  have hgeom_lim : Tendsto (fun N ↦ (k : ℝ) * (q ^ (Nat.floor ((n N : ℝ) ^ β) + 1) / (1 - q)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun N ↦ q ^ (Nat.floor ((n N : ℝ) ^ β) + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp hK₁_top
    simpa only [zero_div, mul_zero] using (tendsto_const_nhds (x := (k : ℝ))).mul
      (hpow.div_const (1 - q))
  have hlin_top : Tendsto (fun N ↦ (a₀ / (4 * k₁)) * Real.log (n N) - 3) atTop atTop := by
    simp_rw [sub_eq_add_neg]
    exact (hlog_top.const_mul_atTop (div_pos ha₀_pos (by linarith))).atTop_add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom_lim
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_ge_atTop (max 2 (2 * k)), hlam.eventually_le_atBot 0, hκ_ev,
    hα_ev, hrpow_top.eventually_ge_atTop 1, hlog_top.eventually_ge_atTop 0,
    hlin_top.eventually_ge_atTop 1, hklog_rpow] with
    N hn_ge hlamN hκN hαN hrpow1 hlog0 hlin1 hklogN
  have hn2 : 2 ≤ n N := (le_max_left 2 (2 * k)).trans hn_ge
  have hn2k : 2 * k ≤ n N := (le_max_right 2 (2 * k)).trans hn_ge
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  have hκ_pos : 0 < kappaVal (n N) (m N) (P N) (G N) := lt_of_lt_of_le hk₀_pos hκN.1
  have hm_div_ge : Real.log (n N) / k₁ ≤ (m N : ℝ) / n N := by
    have hlam_eq : (m N : ℝ) / n N =
        (Real.log (n N) - lambdaVal (n N) (m N) (P N) (G N) 0) /
          kappaVal (n N) (m N) (P N) (G N) := by
      rw [lambdaVal_def, Nat.cast_zero, zero_mul, add_zero]
      field_simp [hκ_pos.ne']; ring
    rw [hlam_eq]
    calc Real.log (n N) / k₁
        ≤ Real.log (n N) / kappaVal (n N) (m N) (P N) (G N) :=
          div_le_div_of_nonneg_left hlog0 hκ_pos hκN.2
      _ ≤ (Real.log (n N) - lambdaVal (n N) (m N) (P N) (G N) 0) /
            kappaVal (n N) (m N) (P N) (G N) :=
          div_le_div_of_nonneg_right (by linarith) hκ_pos.le
  have hs_le : ∀ s ∈ Finset.Icc 1 k,
      ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
        ∑ r ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) ((n N - s) / 2),
          ∑ U ∈ (Finset.univ \ S).powersetCard r,
            (P N).real {ω | ¬ ConnectsSets (unionGraph (G N · ω))
              (U : Set (Fin (n N)))
              ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ} ≤
      q ^ (Nat.floor ((n N : ℝ) ^ β) + 1) / (1 - q) := by
    intro s hs
    obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
    rw [Finset.sum_comm]
    have hr_le : ∀ r ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) ((n N - s) / 2),
        ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
          ∑ U ∈ (Finset.univ \ S).powersetCard r,
            (P N).real {ω | ¬ ConnectsSets (unionGraph (G N · ω))
              (U : Set (Fin (n N)))
              ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ} ≤ q ^ r := by
      intro r hr
      obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Icc.mp hr
      have hr_gt_rpow : (n N : ℝ) ^ β < (r : ℝ) :=
        (by push_cast; exact Nat.lt_floor_add_one _ :
          (n N : ℝ) ^ β < ((Nat.floor ((n N : ℝ) ^ β) + 1 : ℕ) : ℝ)).trans_le
          (Nat.cast_le.mpr hr_lo)
      have hr1 : 1 ≤ r := by
        have : (1 : ℝ) < (r : ℝ) := hrpow1.trans_lt hr_gt_rpow
        exact_mod_cast this.le
      have hSU_prob : ∀ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
          ∀ U ∈ (Finset.univ \ S).powersetCard r,
            (P N).real {ω | ¬ ConnectsSets (unionGraph (G N · ω))
              (U : Set (Fin (n N)))
              ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ} ≤
            Real.exp (-(1 / 2 : ℝ) * alphaVal (n N) (m N) (P N) (G N) *
              (r : ℝ) * ((m N : ℝ) / n N)) := by
        intro S hS_mem U hU_mem
        have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS_mem).2
        obtain ⟨hUS_sub, hU_card⟩ := Finset.mem_powersetCard.mp hU_mem
        have hSU : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU ↦
          (Finset.mem_sdiff.mp (hUS_sub hxU)).2 hxS
        let W : Finset (Fin (n N)) := Finset.univ \ (S ∪ U)
        have hW_coe : (W : Set (Fin (n N))) =
            ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ := by
          ext x; simp [W]
        have hUW : Disjoint U W := Finset.disjoint_left.mpr fun x hxU hxW ↦
          (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right S hxU)
        have hW_card : W.card = n N - (s + r) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ (S ∪ U)),
            Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hSU,
            hS_card, hU_card]
        rw [← hW_coe]
        refine (prod_probReal_not_connectsSets_disjoint_le hn2 (hIndep N) (hSymm N) hUW).trans
          (Real.exp_le_exp.mpr ?_)
        rw [hU_card, hW_card]
        have hW_ge : ((n N : ℝ) - 1) / 4 ≤ (n N - (s + r) : ℕ) := by
          have hnat : n N ≤ 2 * (n N - (s + r)) + k := by omega
          have hnat2 : n N ≤ 4 * (n N - (s + r)) := by omega
          have hR : (n N : ℝ) ≤ 4 * ((n N - (s + r) : ℕ) : ℝ) := by exact_mod_cast hnat2
          linarith
        have hn1_pos : 0 < (n N : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hn2
          linarith
        have hfrac : (1 / 4 : ℝ) ≤ ((n N - (s + r) : ℕ) : ℝ) / ((n N : ℝ) - 1) := by
          rw [le_div_iff₀ hn1_pos]; linarith
        have hcoeff_nn : 0 ≤ 2 * alphaVal (n N) (m N) (P N) (G N) *
            (r : ℝ) * ((m N : ℝ) / n N) := by
          refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (alphaVal_nonneg _ _ _ _))
            (Nat.cast_nonneg r)) (by positivity)
        calc -2 * alphaVal (n N) (m N) (P N) (G N) *
                ((r : ℝ) * ((n N - (s + r) : ℕ) : ℝ) / ((n N : ℝ) * ((n N : ℝ) - 1))) * (m N : ℝ)
            = -(2 * alphaVal (n N) (m N) (P N) (G N) * (r : ℝ) * ((m N : ℝ) / n N)) *
                (((n N - (s + r) : ℕ) : ℝ) / ((n N : ℝ) - 1)) := by
              field_simp [hn_pos.ne', hn1_pos.ne']
          _ ≤ -(2 * alphaVal (n N) (m N) (P N) (G N) * (r : ℝ) * ((m N : ℝ) / n N)) *
                (1 / 4 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hfrac hcoeff_nn
              linarith
          _ = -(1 / 2 : ℝ) * alphaVal (n N) (m N) (P N) (G N) *
                (r : ℝ) * ((m N : ℝ) / n N) := by ring
      have hcard_S : (((Finset.univ : Finset (Fin (n N))).powersetCard s).card : ℝ) ≤
          Real.exp ((r : ℝ)) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have h1 : ((n N).choose s : ℝ) ≤ (n N : ℝ) ^ s := by
          exact_mod_cast Nat.choose_le_pow (n N) s
        have h2 : (n N : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log (n N)) := by
          conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
        have h3 : (s : ℝ) * Real.log (n N) ≤ (r : ℝ) := by
          have hs_k : (s : ℝ) * Real.log (n N) ≤ (k : ℝ) * Real.log (n N) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsk) hlog0
          exact (hs_k.trans hklogN).trans hr_gt_rpow.le
        exact (h1.trans_eq h2).trans (Real.exp_le_exp.mpr h3)
      have hcard_U : ∀ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
          (((Finset.univ \ S).powersetCard r).card : ℝ) ≤
            Real.exp (2 * (r : ℝ) + (1 - β) * (r : ℝ) * Real.log (n N)) := by
        intro S hS_mem
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hS_mem).2]
        have hch_mono : ((n N - s).choose r : ℝ) ≤ ((n N).choose r : ℝ) := by
          exact_mod_cast Nat.choose_le_choose r (Nat.sub_le (n N) s)
        exact hch_mono.trans (choose_le_exp_rpow_cut (by omega) hr1 hr_gt_rpow.le)
      let E_prob : ℝ := Real.exp (-(1 / 2 : ℝ) * alphaVal (n N) (m N) (P N) (G N) *
        (r : ℝ) * ((m N : ℝ) / n N))
      let E_U : ℝ := Real.exp (2 * (r : ℝ) + (1 - β) * (r : ℝ) * Real.log (n N))
      have hsum_inner : ∀ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
          ∑ U ∈ (Finset.univ \ S).powersetCard r,
            (P N).real {ω | ¬ ConnectsSets (unionGraph (G N · ω))
              (U : Set (Fin (n N)))
              ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ} ≤ E_U * E_prob := by
        intro S hS_mem
        calc ∑ U ∈ (Finset.univ \ S).powersetCard r,
                (P N).real {ω | ¬ ConnectsSets (unionGraph (G N · ω))
                  (U : Set (Fin (n N)))
                  ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ}
            ≤ ∑ _ ∈ (Finset.univ \ S).powersetCard r, E_prob :=
              Finset.sum_le_sum (hSU_prob S hS_mem)
          _ = (((Finset.univ \ S).powersetCard r).card : ℝ) * E_prob := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ E_U * E_prob :=
              mul_le_mul_of_nonneg_right (hcard_U S hS_mem) (Real.exp_pos _).le
      have hexp_q : Real.exp (r : ℝ) * (E_U * E_prob) ≤ q ^ r := by
        dsimp only [E_U, E_prob]
        rw [← Real.exp_add, ← Real.exp_add,
          show q ^ r = Real.exp ((r : ℝ) * (-1)) by
            dsimp only [q]; rw [← Real.exp_nat_mul, mul_comm]]
        refine Real.exp_le_exp.mpr ?_
        have hα_prod : a₀ * (Real.log (n N) / k₁) ≤
            alphaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N) :=
          mul_le_mul hαN.le hm_div_ge (div_nonneg hlog0 hk₁_pos.le) (alphaVal_nonneg _ _ _ _)
        have h1β_eq : 1 - β = a₀ / (4 * k₁) := by dsimp only [β]; ring
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hstep : 3 + (1 - β) * Real.log (n N) -
            (1 / 2 : ℝ) * (alphaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N)) ≤ -1 := by
          rw [h1β_eq]
          have halg : (1 / 2 : ℝ) * (a₀ * (Real.log (n N) / k₁)) =
              2 * ((a₀ / (4 * k₁)) * Real.log (n N)) := by ring
          linarith
        calc (r : ℝ) + (2 * (r : ℝ) + (1 - β) * (r : ℝ) * Real.log (n N) +
                (-(1 / 2 : ℝ) * alphaVal (n N) (m N) (P N) (G N) *
                  (r : ℝ) * ((m N : ℝ) / n N)))
            = (r : ℝ) * (3 + (1 - β) * Real.log (n N) -
                (1 / 2 : ℝ) * (alphaVal (n N) (m N) (P N) (G N) * ((m N : ℝ) / n N))) := by ring
          _ ≤ (r : ℝ) * (-1) := mul_le_mul_of_nonneg_left hstep hr_nn
      calc ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
              ∑ U ∈ (Finset.univ \ S).powersetCard r,
                (P N).real {ω | ¬ ConnectsSets (unionGraph (G N · ω))
                  (U : Set (Fin (n N)))
                  ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ}
          ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s, (E_U * E_prob) :=
            Finset.sum_le_sum hsum_inner
        _ = (((Finset.univ : Finset (Fin (n N))).powersetCard s).card : ℝ) * (E_U * E_prob) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (r : ℝ) * (E_U * E_prob) :=
            mul_le_mul_of_nonneg_right hcard_S (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ ≤ q ^ r := hexp_q
    exact (Finset.sum_le_sum hr_le).trans (sum_Icc_pow_le_geom_cut hq0.le hq1 _ _)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · calc ∑ s ∈ Finset.Icc 1 k,
            ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
              ∑ r ∈ Finset.Icc (Nat.floor ((n N : ℝ) ^ β) + 1) ((n N - s) / 2),
                ∑ U ∈ (Finset.univ \ S).powersetCard r,
                  (P N).real {ω | ¬ ConnectsSets (unionGraph (G N · ω))
                    (U : Set (Fin (n N)))
                    ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ}
        ≤ ∑ _ ∈ Finset.Icc 1 k, (q ^ (Nat.floor ((n N : ℝ) ^ β) + 1) / (1 - q)) :=
          Finset.sum_le_sum hs_le
      _ = (k : ℝ) * (q ^ (Nat.floor ((n N : ℝ) ^ β) + 1) / (1 - q)) := by
          rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]

end CutSums

/-! ### 3. Cut-Expansion Lemma -/

section CutExpansionLemma

/-- **Cut-expansion lemma** under `m / n → ∞` and `m = O(n log n)`: for `1 ≤ k`, when
`λ_N(0) → -∞`, `0 < liminf α_N`, and the `(k + 2)`-th mixture moment is bounded, the probability
that `unionGraph (G N · ω)` is connected and satisfies `HasCutMidComponent ... k` tends to `0`. -/
theorem lemmaL2_2_connected_of_isBigO {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {k : ℕ} (hk : 1 ≤ k)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hmom : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ momentVal (n N) (m N) (P N) (G N) (k + 2)))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω | HasCutMidComponent (unionGraph (G N · ω)) k ∧
      (unionGraph (G N · ω)).Connected}) atTop (𝓝 0) := by
  have hG : ∀ N i, AEMeasurable (G N i) (P N) :=
    fun N i ↦ (hSymm N i (Equiv.refl _)).aemeasurable_snd
  have hUI : UniformlyIntegrableXLogX n m P G :=
    uniformlyIntegrableXLogX_of_momentVal_bdd hG (by omega : 2 ≤ k + 2) hmom
  obtain ⟨β, hβ, hS2⟩ := tendsto_largeCutSum_zero k hn hIndep hSymm hUI hα hlam
  have hS1 := tendsto_smallCutSum_zero hk hn hm_div hmO hIndep hSymm hmom hlam hβ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hS1.add hS2)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun N ↦ ?_)
  let K₁ : ℕ := Nat.floor ((n N : ℝ) ^ β)
  let Ev1 : Set (Ω N) :=
    ⋃ s ∈ Finset.Icc 1 k,
      ⋃ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
        ⋃ r ∈ Finset.Icc 2 K₁,
          ⋃ U ∈ (Finset.univ \ S).powersetCard r,
            {ω | MinCutPred (unionGraph (G N · ω)) S U}
  let Ev2 : Set (Ω N) :=
    ⋃ s ∈ Finset.Icc 1 k,
      ⋃ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
        ⋃ r ∈ Finset.Icc (K₁ + 1) ((n N - s) / 2),
          ⋃ U ∈ (Finset.univ \ S).powersetCard r,
            {ω | ¬ ConnectsSets (unionGraph (G N · ω)) (U : Set (Fin (n N)))
              ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ}
  have hsub : {ω | HasCutMidComponent (unionGraph (G N · ω)) k ∧
      (unionGraph (G N · ω)).Connected} ⊆ Ev1 ∪ Ev2 := by
    intro ω ⟨hB, hconn⟩
    obtain ⟨S, U, hS1, hSk, hSU, hr2, hrn, hmin⟩ := exists_minimal_cutPair hconn hB
    have hs_mem : S.card ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hS1, hSk⟩
    have hS_mem : S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard S.card :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩
    have hU_mem : U ∈ (Finset.univ \ S).powersetCard U.card :=
      Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hSU hx⟩, rfl⟩
    rcases le_or_gt U.card K₁ with hle | hgt
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨S.card, hs_mem,
        Set.mem_iUnion₂.mpr ⟨S, hS_mem,
          Set.mem_iUnion₂.mpr ⟨U.card, Finset.mem_Icc.mpr ⟨hr2, hle⟩,
            Set.mem_iUnion₂.mpr ⟨U, hU_mem, hmin⟩⟩⟩⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨S.card, hs_mem,
        Set.mem_iUnion₂.mpr ⟨S, hS_mem,
          Set.mem_iUnion₂.mpr ⟨U.card, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Set.mem_iUnion₂.mpr ⟨U, hU_mem, (minCutPred_iff.mp hmin).2.1⟩⟩⟩⟩)
  have hEv1_le : (P N).real Ev1 ≤
      ∑ s ∈ Finset.Icc 1 k,
        ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
          ∑ r ∈ Finset.Icc 2 K₁,
            ∑ U ∈ (Finset.univ \ S).powersetCard r,
              (P N).real {ω | MinCutPred (unionGraph (G N · ω)) S U} :=
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
      (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          measureReal_biUnion_finset_le _ _)))
  have hEv2_le : (P N).real Ev2 ≤
      ∑ s ∈ Finset.Icc 1 k,
        ∑ S ∈ (Finset.univ : Finset (Fin (n N))).powersetCard s,
          ∑ r ∈ Finset.Icc (K₁ + 1) ((n N - s) / 2),
            ∑ U ∈ (Finset.univ \ S).powersetCard r,
              (P N).real {ω | ¬ ConnectsSets (unionGraph (G N · ω)) (U : Set (Fin (n N)))
                ((S ∪ U : Finset (Fin (n N))) : Set (Fin (n N)))ᶜ} :=
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
      (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          measureReal_biUnion_finset_le _ _)))
  exact (measureReal_mono hsub (measure_ne_top (P N) _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hEv1_le hEv2_le))

/-- **Cut-expansion lemma** for `{ω | HasCutMidComponent ... k ∧ Connected ∧ NoCutIsolated ... k}`
under `m / n → ∞` and `m = O(n log n)`. -/
theorem lemmaL2_2_of_isBigO {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {k : ℕ} (hk : 1 ≤ k)
    (hn : Tendsto n atTop atTop)
    (hm_div : Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hmom : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ momentVal (n N) (m N) (P N) (G N) (k + 2)))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω | HasCutMidComponent (unionGraph (G N · ω)) k ∧
      (unionGraph (G N · ω)).Connected ∧ NoCutIsolated (unionGraph (G N · ω)) k})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (lemmaL2_2_connected_of_isBigO hk hn hm_div hmO hIndep hSymm hα hmom hlam)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun N ↦
      measureReal_mono (fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩) (measure_ne_top (P N) _))

private lemma tendsto_div_atTop_of_mul_log_isBigO {n m : ℕ → ℕ}
    (hn : Tendsto n atTop atTop)
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ))) :
    Tendsto (fun N ↦ (m N : ℝ) / n N) atTop atTop := by
  obtain ⟨c, hc_pos, hcm⟩ := Asymptotics.isBigO_iff'.mp hm_lower
  have hlog_top : Tendsto (fun N ↦ Real.log (n N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  refine tendsto_atTop_mono' atTop ?_ (hlog_top.const_mul_atTop (inv_pos.mpr hc_pos))
  filter_upwards [hcm, hn.eventually_ge_atTop 2] with N hN hn2
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  have hlog_nn : 0 ≤ Real.log (n N) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n N))
  rw [Real.norm_of_nonneg (mul_nonneg hn_pos.le hlog_nn),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hN
  rw [inv_mul_eq_div, div_le_div_iff₀ hc_pos hn_pos]
  linarith

/-- **Cut-expansion lemma** in the `n log n ≍ m` regime: for `1 ≤ k`, when `λ_N(0) → -∞`,
`m = O(n log n)`, `n log n = O(m)`, `0 < liminf α_N`, and `momentVal (k + 2)` is bounded,
`P_N{HasCutMidComponent ... k ∧ Connected ∧ NoCutIsolated ... k} → 0`. -/
theorem lemmaL2_2 {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {k : ℕ} (hk : 1 ≤ k)
    (hn : Tendsto n atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hmom : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ momentVal (n N) (m N) (P N) (G N) (k + 2)))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω | HasCutMidComponent (unionGraph (G N · ω)) k ∧
      (unionGraph (G N · ω)).Connected ∧ NoCutIsolated (unionGraph (G N · ω)) k})
      atTop (𝓝 0) :=
  lemmaL2_2_of_isBigO hk hn (tendsto_div_atTop_of_mul_log_isBigO hn hm_lower)
    hmO hIndep hSymm hα hmom hlam

/-- **Cut-expansion lemma** stated directly with `IsVertexConnected 1` in the `n log n ≍ m`
regime. -/
theorem lemmaL2_2_isVertexConnected_one {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    {k : ℕ} (hk : 1 ≤ k)
    (hn : Tendsto n atTop atTop)
    (hmO : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hm_lower : (fun N ↦ (n N : ℝ) * Real.log (n N)) =O[atTop] (fun N ↦ (m N : ℝ)))
    (hIndep : ∀ N, iIndepFun (G N) (P N))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hα : 0 < Filter.liminf (fun N ↦ alphaVal (n N) (m N) (P N) (G N)) atTop)
    (hmom : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ momentVal (n N) (m N) (P N) (G N) (k + 2)))
    (hlam : Tendsto (fun N ↦ lambdaVal (n N) (m N) (P N) (G N) 0) atTop atBot) :
    Tendsto (fun N ↦ (P N).real {ω | HasCutMidComponent (unionGraph (G N · ω)) k ∧
      (unionGraph (G N · ω)).IsVertexConnected 1 ∧ NoCutIsolated (unionGraph (G N · ω)) k})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (lemmaL2_2 hk hn hmO hm_lower hIndep hSymm hα hmom hlam)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun N ↦
      measureReal_mono (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, connected_of_isVertexConnected_one h2, h3⟩)
        (measure_ne_top (P N) _))

end CutExpansionLemma

end Papers.arxiv_2602_02166

end
