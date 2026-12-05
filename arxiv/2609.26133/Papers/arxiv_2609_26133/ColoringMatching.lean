module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "A rate for the average
   vacancy of uniformly random matchings in linear hypergraphs", arXiv:2609.26133,
   https://arxiv.org/abs/2609.26133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MolloyReed
public import Papers.arxiv_2609_26133.Defs
public import Papers.arxiv_2609_26133.Trimming

/-!
# List Edge-Coloring, Loss Asymptotics, and Large Matchings in the Trimmed Sample

This module formalizes Section 6 and the asymptotic rates
(`\label{eq:loga}`--`\label{eq:etaL}`) of `main.tex`:
the monotone form of the Molloy--Reed list-edge-coloring bound, the relative colouring and
pigeonhole loss functions `mrKappa`, `mrEta`, and `mrTargetSize`, their `D → ∞` asymptotic decay
and sharp secondary rates, the large-matching probability lower bound in the trimmed sample
(`prob_exists_matching_trimmed_ge_half_of_bound` and `prob_exists_matching_trimmed_ge_half`),
and a joint non-vacuity witness on `affineLineHypergraph`.

## Main declarations

- **Molloy--Reed monotonicity bridge**:
  `Papers.arxiv_2609_26133.molloyReedPsi_strictMonoOn_paper`,
  `Papers.arxiv_2609_26133.listChromaticIndex_le_molloyReedPsi_of_maxDegree_le`.
- **Loss functions and exact algebraic identities**:
  `Papers.arxiv_2609_26133.mrKappa`, `Papers.arxiv_2609_26133.mrKappa_def`,
  `Papers.arxiv_2609_26133.mrKappa_nonneg`,
  `Papers.arxiv_2609_26133.molloyReedPsi_trimDegThreshold_eq`,
  `Papers.arxiv_2609_26133.mrEta`, `Papers.arxiv_2609_26133.mrEta_def`,
  `Papers.arxiv_2609_26133.mrEta_eq_add_div`,
  `Papers.arxiv_2609_26133.mrTargetSize`, `Papers.arxiv_2609_26133.mrTargetSize_def`.
- **Asymptotic smallness and sharp secondary rates (`\label{lem:kappa-small}`,
  `\label{eq:loga}`--`\label{eq:etaL}`)**:
  `Papers.arxiv_2609_26133.tendsto_trimDelta_atTop`,
  `Papers.arxiv_2609_26133.tendsto_trimLog_sq_div_trimTargetDeg`,
  `Papers.arxiv_2609_26133.tendsto_trimTailEps_atTop`,
  `Papers.arxiv_2609_26133.tendsto_trimLog_mul_sqrt_trimTailEps`,
  `Papers.arxiv_2609_26133.tendsto_mrKappa_atTop`,
  `Papers.arxiv_2609_26133.tendsto_trimLog_mul_mrKappa`,
  `Papers.arxiv_2609_26133.tendsto_mrEta_atTop`,
  `Papers.arxiv_2609_26133.tendsto_trimLog_mul_mrEta`,
  `Papers.arxiv_2609_26133.tendsto_log_trimTargetDeg_sub`,
  `Papers.arxiv_2609_26133.tendsto_log_trimTargetDeg_div`,
  `Papers.arxiv_2609_26133.eventually_mrEta_mem_Ioo`,
  `Papers.arxiv_2609_26133.eventually_trim_good_lower_bounds`.
- **Large matching in the trimmed sample**:
  `Papers.arxiv_2609_26133.prob_exists_matching_trimmed_ge_half_of_bound`,
  `Papers.arxiv_2609_26133.prob_exists_matching_trimmed_ge_half`.
- **Joint non-vacuity witness**:
  `Papers.arxiv_2609_26133.exists_affineLineHypergraph_coloringMatching_witness`.

## Source correspondence

- `main.tex`, Sections 6--7:
  - `\label{lem:MRmono}`: `Papers.arxiv_2609_26133.molloyReedPsi_strictMonoOn_paper`,
    `Papers.arxiv_2609_26133.listChromaticIndex_le_molloyReedPsi_of_maxDegree_le`.
  - `\label{eq:kappa}`: `Papers.arxiv_2609_26133.mrKappa`,
    `Papers.arxiv_2609_26133.mrKappa_def`,
    `Papers.arxiv_2609_26133.molloyReedPsi_trimDegThreshold_eq`.
  - `\label{eq:eta}`: `Papers.arxiv_2609_26133.mrEta`,
    `Papers.arxiv_2609_26133.mrEta_def`, `Papers.arxiv_2609_26133.mrEta_eq_add_div`,
    `Papers.arxiv_2609_26133.mrTargetSize`, `Papers.arxiv_2609_26133.mrTargetSize_def`.
  - `\label{lem:kappa-small}`: `Papers.arxiv_2609_26133.tendsto_trimDelta_atTop`,
    `Papers.arxiv_2609_26133.tendsto_trimTailEps_atTop`,
    `Papers.arxiv_2609_26133.tendsto_mrKappa_atTop`,
    `Papers.arxiv_2609_26133.tendsto_mrEta_atTop`,
    `Papers.arxiv_2609_26133.eventually_mrEta_mem_Ioo`,
    `Papers.arxiv_2609_26133.eventually_trim_good_lower_bounds`.
  - `\label{eq:loga}`--`\label{eq:etaL}`:
    `Papers.arxiv_2609_26133.tendsto_log_trimTargetDeg_sub`,
    `Papers.arxiv_2609_26133.tendsto_log_trimTargetDeg_div`,
    `Papers.arxiv_2609_26133.tendsto_trimLog_mul_mrKappa`,
    `Papers.arxiv_2609_26133.tendsto_trimLog_mul_sqrt_trimTailEps`,
    `Papers.arxiv_2609_26133.tendsto_trimLog_mul_mrEta`.
  - `\label{lem:largematching}`:
    `Papers.arxiv_2609_26133.prob_exists_matching_trimmed_ge_half_of_bound`,
    `Papers.arxiv_2609_26133.prob_exists_matching_trimmed_ge_half`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_26133

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.UniformHypergraph
open TauCeti (UniformHypergraph)
open scoped ENNReal unitInterval Topology

/-! ### 1. Molloy--Reed Monotonicity Bridge -/

section MolloyReedMonotonicity

/-- For fixed `k : ℕ` and `c ≥ 0`, `molloyReedPsi k c` is strictly increasing on `[1, ∞)`. -/
theorem molloyReedPsi_strictMonoOn_paper (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    StrictMonoOn (molloyReedPsi k c) (Set.Ici 1) :=
  strictMonoOn_molloyReedPsi k hc

/-- **Molloy--Reed monotone bound**: for every `k : ℕ`, there exists
`c ≥ 0` such that every linear `k`-uniform hypergraph `G` on a nonempty finite vertex type `V`
with `1 ≤ G.maxDegree` and `(G.maxDegree : ℝ) ≤ T` satisfies
`(G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c T`. -/
theorem listChromaticIndex_le_molloyReedPsi_of_maxDegree_le.{u} (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : UniformHypergraph k V)
        {T : ℝ}, G.IsLinear → 1 ≤ G.maxDegree → (G.maxDegree : ℝ) ≤ T →
          (G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c T :=
  molloyReed_listChromaticIndex_le_psi.{u} k

end MolloyReedMonotonicity

/-! ### 2. Colouring and Pigeonhole Loss Functions -/

section LossFunctions

/-- Relative Molloy--Reed colouring loss `κ_D = c (1 + δ)^(1 - 1/k) a^(-1/k) (log τ)^4`. -/
noncomputable def mrKappa (k : ℕ) (c : ℝ) (D : ℕ) : ℝ :=
  c * (1 + trimDelta D) ^ (1 - (k : ℝ)⁻¹) * (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹) *
    (Real.log (trimDegThreshold k D)) ^ 4

/-- Definitional unfolding of `Papers.arxiv_2609_26133.mrKappa`. -/
lemma mrKappa_def (k : ℕ) (c : ℝ) (D : ℕ) :
    mrKappa k c D =
      c * (1 + trimDelta D) ^ (1 - (k : ℝ)⁻¹) * (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹) *
        (Real.log (trimDegThreshold k D)) ^ 4 := rfl

/-- Unconditionally, `0 ≤ trimDelta D` for every `D : ℕ`. -/
theorem trimDelta_nonneg (D : ℕ) : 0 ≤ trimDelta D := by
  rw [trimDelta_def, trimLog_def, inv_nonneg]
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hD))

/-- When `0 ≤ c`, `0 ≤ mrKappa k c D`. -/
theorem mrKappa_nonneg (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (D : ℕ) : 0 ≤ mrKappa k c D := by
  rw [mrKappa_def]
  have h1δ : 0 ≤ 1 + trimDelta D := by linarith [trimDelta_nonneg D]
  have hpow4 : 0 ≤ (Real.log (trimDegThreshold k D)) ^ 4 := by
    rw [show (Real.log (trimDegThreshold k D)) ^ 4 = ((Real.log (trimDegThreshold k D)) ^ 2) ^ 2
      by ring]
    exact sq_nonneg _
  exact mul_nonneg
    (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg h1δ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    hpow4

/-- Exact algebraic factorization of `molloyReedPsi k c (trimDegThreshold k D)` when
`0 < trimTargetDeg k D`: `molloyReedPsi k c τ = a * (1 + δ + κ_D)`. -/
theorem molloyReedPsi_trimDegThreshold_eq {k D : ℕ} (c : ℝ)
    (ha : 0 < (trimTargetDeg k D : ℝ)) :
    molloyReedPsi k c (trimDegThreshold k D) =
      (trimTargetDeg k D : ℝ) * (1 + trimDelta D + mrKappa k c D) := by
  have h1δ : 0 ≤ 1 + trimDelta D := by linarith [trimDelta_nonneg D]
  rw [molloyReedPsi_def, mrKappa_def, trimDegThreshold_def, Real.mul_rpow h1δ ha.le]
  have ha_pow : (trimTargetDeg k D : ℝ) * (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹) =
      (trimTargetDeg k D : ℝ) ^ (1 - (k : ℝ)⁻¹) := by
    calc (trimTargetDeg k D : ℝ) * (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹)
        = (trimTargetDeg k D : ℝ) ^ (1 : ℝ) * (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹) := by
            rw [Real.rpow_one]
      _ = (trimTargetDeg k D : ℝ) ^ (1 + -(k : ℝ)⁻¹) := (Real.rpow_add ha _ _).symm
      _ = (trimTargetDeg k D : ℝ) ^ (1 - (k : ℝ)⁻¹) := by rw [sub_eq_add_neg]
  rw [← trimDegThreshold_def]
  calc (1 + trimDelta D) * (trimTargetDeg k D : ℝ) +
        c * ((1 + trimDelta D) ^ (1 - (k : ℝ)⁻¹) * (trimTargetDeg k D : ℝ) ^ (1 - (k : ℝ)⁻¹)) *
          Real.log (trimDegThreshold k D) ^ 4
      = (trimTargetDeg k D : ℝ) * (1 + trimDelta D) +
          c * ((1 + trimDelta D) ^ (1 - (k : ℝ)⁻¹) *
            ((trimTargetDeg k D : ℝ) * (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹))) *
            Real.log (trimDegThreshold k D) ^ 4 := by rw [ha_pow]; ring
    _ = (trimTargetDeg k D : ℝ) *
          (1 + trimDelta D +
            c * (1 + trimDelta D) ^ (1 - (k : ℝ)⁻¹) * (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹) *
              Real.log (trimDegThreshold k D) ^ 4) := by ring

/-- Relative matching-size loss `η_D = 1 - (1 - δ - k √ε_D) / (1 + δ + κ_D)`. -/
noncomputable def mrEta (k : ℕ) (c : ℝ) (D : ℕ) : ℝ :=
  1 - (1 - trimDelta D - (k : ℝ) * Real.sqrt (trimTailEps k D)) /
    (1 + trimDelta D + mrKappa k c D)

/-- Definitional unfolding of `Papers.arxiv_2609_26133.mrEta`. -/
lemma mrEta_def (k : ℕ) (c : ℝ) (D : ℕ) :
    mrEta k c D =
      1 - (1 - trimDelta D - (k : ℝ) * Real.sqrt (trimTailEps k D)) /
        (1 + trimDelta D + mrKappa k c D) := rfl

/-- When `1 + trimDelta D + mrKappa k c D ≠ 0`, `mrEta` equals
`(2 δ + κ_D + k √ε_D) / (1 + δ + κ_D)`. -/
theorem mrEta_eq_add_div {k D : ℕ} {c : ℝ}
    (hden : 1 + trimDelta D + mrKappa k c D ≠ 0) :
    mrEta k c D =
      (2 * trimDelta D + mrKappa k c D + (k : ℝ) * Real.sqrt (trimTailEps k D)) /
        (1 + trimDelta D + mrKappa k c D) := by
  rw [mrEta_def]
  field_simp [hden]
  ring

/-- When `0 ≤ c`, the denominator `1 + trimDelta D + mrKappa k c D` is at least `1`. -/
theorem one_le_one_add_trimDelta_add_mrKappa (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (D : ℕ) :
    1 ≤ 1 + trimDelta D + mrKappa k c D := by
  linarith [trimDelta_nonneg D, mrKappa_nonneg k hc D]

/-- When `0 ≤ c`, `0 ≤ mrEta k c D`. -/
theorem mrEta_nonneg (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (D : ℕ) : 0 ≤ mrEta k c D := by
  have hden : 0 < 1 + trimDelta D + mrKappa k c D :=
    zero_lt_one.trans_le (one_le_one_add_trimDelta_add_mrKappa k hc D)
  rw [mrEta_eq_add_div hden.ne']
  exact div_nonneg (by positivity [trimDelta_nonneg D, mrKappa_nonneg k hc D]) hden.le

/-- When `0 ≤ c` and `2 ≤ D`, `0 < mrEta k c D`. -/
theorem mrEta_pos (k : ℕ) {c : ℝ} (hc : 0 ≤ c) {D : ℕ} (hD : 2 ≤ D) : 0 < mrEta k c D := by
  have hden : 0 < 1 + trimDelta D + mrKappa k c D :=
    zero_lt_one.trans_le (one_le_one_add_trimDelta_add_mrKappa k hc D)
  have hδ : 0 < trimDelta D := by
    rw [trimDelta_def]
    exact inv_pos.mpr (trimLog_pos hD)
  rw [mrEta_eq_add_div hden.ne']
  have hnum : 0 < 2 * trimDelta D + mrKappa k c D + (k : ℝ) * Real.sqrt (trimTailEps k D) := by
    have h1 : 0 ≤ mrKappa k c D := mrKappa_nonneg k hc D
    have h2 : 0 ≤ (k : ℝ) * Real.sqrt (trimTailEps k D) := by positivity
    linarith
  exact div_pos hnum hden

/-- When `0 ≤ c`, `mrEta k c D < 1` iff `0 < 1 - trimDelta D - k √ε_D`. -/
theorem mrEta_lt_one_iff (k : ℕ) {c : ℝ} (hc : 0 ≤ c) (D : ℕ) :
    mrEta k c D < 1 ↔ 0 < 1 - trimDelta D - (k : ℝ) * Real.sqrt (trimTailEps k D) := by
  have hden : 0 < 1 + trimDelta D + mrKappa k c D :=
    zero_lt_one.trans_le (one_le_one_add_trimDelta_add_mrKappa k hc D)
  rw [mrEta_def, sub_lt_self_iff, div_pos_iff_of_pos_right hden]

/-- The target matching size `s_D = (1 - η_D) * (E / D)`. -/
noncomputable def mrTargetSize (k : ℕ) (c : ℝ) (D E : ℕ) : ℝ :=
  (1 - mrEta k c D) * ((E : ℝ) / (D : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2609_26133.mrTargetSize`. -/
lemma mrTargetSize_def (k : ℕ) (c : ℝ) (D E : ℕ) :
    mrTargetSize k c D E = (1 - mrEta k c D) * ((E : ℝ) / (D : ℝ)) := rfl

end LossFunctions

/-! ### 3. Asymptotics and Sharp Secondary Rates (`\label{lem:kappa-small}`,
`\label{eq:loga}`--`\label{eq:etaL}`) -/

section Asymptotics

private lemma tendsto_trimLog_atTop : Tendsto trimLog atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).congr fun D ↦ (trimLog_def D).symm

private lemma tendsto_log_trimLog_atTop :
    Tendsto (fun D : ℕ ↦ Real.log (trimLog D)) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_trimLog_atTop).congr fun _ ↦ rfl

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
  have hzero : Tendsto (fun u : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have htwo : Tendsto (fun u : ℝ ↦ 2 / Real.sqrt u) atTop (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun u hu ↦ ?_⟩
      exact (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le
        (Real.sqrt_le_sqrt hu))
    have hmul : Tendsto (fun u : ℝ ↦ (2 : ℝ) * (Real.sqrt u)⁻¹) atTop (𝓝 ((2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul ((tendsto_inv_atTop_zero.comp hsqrt).congr fun _ ↦ rfl)
    simpa only [div_eq_mul_inv, mul_zero] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero htwo ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact div_nonneg (Real.log_nonneg hu) (zero_le_one.trans hu)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hlog : Real.log u ≤ 2 * Real.sqrt u := by
      have hsq : u = Real.sqrt u ^ 2 := (Real.sq_sqrt hu_pos.le).symm
      calc Real.log u = Real.log (Real.sqrt u ^ 2) := by rw [← hsq]
        _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt u - 1) := by linarith [Real.log_le_sub_one_of_pos hs_pos]
        _ ≤ 2 * Real.sqrt u := by linarith
    have hdiv : Real.log u / u ≤ (2 * Real.sqrt u) / (Real.sqrt u ^ 2) := by
      rw [Real.sq_sqrt hu_pos.le]
      exact div_le_div_of_nonneg_right hlog hu_pos.le
    calc Real.log u / u ≤ (2 * Real.sqrt u) / (Real.sqrt u ^ 2) := hdiv
      _ = 2 / Real.sqrt u := by field_simp [hs_pos.ne']

private lemma eventually_trimTargetDeg_sandwich (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ D : ℕ in atTop,
      4 ≤ trimLog D ∧
      2 ≤ Real.log (trimLog D) ∧
      (1 / 2 : ℝ) * (trimLog D ^ k * Real.log (trimLog D) ^ (5 * k)) ≤
        (trimTargetDeg k D : ℝ) ∧
      (trimTargetDeg k D : ℝ) ≤ trimLog D ^ k * Real.log (trimLog D) ^ (5 * k) ∧
      2 ≤ trimTargetDeg k D := by
  filter_upwards [tendsto_trimLog_atTop.eventually_ge_atTop 4,
    tendsto_log_trimLog_atTop.eventually_ge_atTop 2] with D hL hLL
  let x : ℝ := trimLog D ^ k * Real.log (trimLog D) ^ (5 * k)
  have hx_ge : 16 ≤ x := by
    have hLk : (16 : ℝ) ≤ trimLog D ^ k := by
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ trimLog D ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
        _ ≤ trimLog D ^ k := pow_le_pow_right₀ (by linarith) hk
    have hLLk : (1 : ℝ) ≤ Real.log (trimLog D) ^ (5 * k) :=
      one_le_pow₀ (by linarith)
    calc (16 : ℝ) = 16 * 1 := by ring
      _ ≤ trimLog D ^ k * Real.log (trimLog D) ^ (5 * k) :=
          mul_le_mul hLk hLLk zero_le_one (by positivity)
  have hx_nn : 0 ≤ x := by linarith
  have hfloor_lt : x - 1 < (trimTargetDeg k D : ℝ) := by
    rw [trimTargetDeg_def]; linarith [Nat.lt_floor_add_one x]
  have hhalf : (1 / 2 : ℝ) * x ≤ (trimTargetDeg k D : ℝ) := by linarith
  have hle : (trimTargetDeg k D : ℝ) ≤ x := by
    rw [trimTargetDeg_def]; exact Nat.floor_le hx_nn
  have ha2 : 2 ≤ trimTargetDeg k D := by
    have haR : (2 : ℝ) ≤ (trimTargetDeg k D : ℝ) := by linarith
    exact_mod_cast haR
  exact ⟨hL, hLL, hhalf, hle, ha2⟩

/-- As `D → ∞`, `trimDelta D = (log D)⁻¹ → 0`. -/
theorem tendsto_trimDelta_atTop : Tendsto trimDelta atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_trimLog_atTop).congr fun D ↦ (trimDelta_def D).symm

/-- For `k ≥ 2`, `(trimLog D)^2 / (trimTargetDeg k D : ℝ) → 0` as `D → ∞`. -/
theorem tendsto_trimLog_sq_div_trimTargetDeg (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun D : ℕ ↦ trimLog D ^ 2 / (trimTargetDeg k D : ℝ)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun D : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hupper : Tendsto (fun D : ℕ ↦ 2 / Real.log (trimLog D)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun D : ℕ ↦ (2 : ℝ) * (Real.log (trimLog D))⁻¹) atTop (𝓝 ((2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_inv_atTop_zero.comp tendsto_log_trimLog_atTop).congr fun _ ↦ rfl)
    simpa only [div_eq_mul_inv, mul_zero] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hupper ?_ ?_
  · exact Eventually.of_forall fun D ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_trimTargetDeg_sandwich k hk] with D ⟨hL, hLL, hhalf, _, _⟩
    have hL_pos : 0 < trimLog D := by linarith
    have hLL_pos : 0 < Real.log (trimLog D) := by linarith
    have hden : (1 / 2 : ℝ) * (trimLog D ^ 2 * Real.log (trimLog D)) ≤
        (trimTargetDeg k D : ℝ) := by
      have hLk : trimLog D ^ 2 ≤ trimLog D ^ k := pow_le_pow_right₀ (by linarith) hk
      have hLLk : Real.log (trimLog D) ≤ Real.log (trimLog D) ^ (5 * k) :=
        le_self_pow₀ (by linarith) (by omega)
      have hprod : trimLog D ^ 2 * Real.log (trimLog D) ≤
          trimLog D ^ k * Real.log (trimLog D) ^ (5 * k) :=
        mul_le_mul hLk hLLk hLL_pos.le (by positivity)
      linarith
    have hden_pos : 0 < (1 / 2 : ℝ) * (trimLog D ^ 2 * Real.log (trimLog D)) := by positivity
    calc trimLog D ^ 2 / (trimTargetDeg k D : ℝ)
        ≤ trimLog D ^ 2 / ((1 / 2 : ℝ) * (trimLog D ^ 2 * Real.log (trimLog D))) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden
      _ = 2 / Real.log (trimLog D) := by field_simp [hL_pos.ne', hLL_pos.ne']

/-- For `k ≥ 2`, `trimLog D * Real.sqrt (trimTailEps k D) → 0` as `D → ∞`. -/
theorem tendsto_trimLog_mul_sqrt_trimTailEps (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun D : ℕ ↦ trimLog D * Real.sqrt (trimTailEps k D)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun D : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hinv : Tendsto (fun D : ℕ ↦ (trimLog D)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_trimLog_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hinv ?_ ?_
  · filter_upwards [tendsto_trimLog_atTop.eventually_ge_atTop 1] with D hL
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_trimTargetDeg_sandwich k hk,
      tendsto_log_trimLog_atTop.eventually_ge_atTop 192] with D ⟨hL, _, hhalf, _, _⟩ hu192
    let u : ℝ := Real.log (trimLog D)
    have hL_pos : 0 < trimLog D := by linarith
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have hLk : trimLog D ^ 2 ≤ trimLog D ^ k := pow_le_pow_right₀ (by linarith) hk
    have hu_pow : u ^ 2 ≤ u ^ (5 * k) := pow_le_pow_right₀ (by dsimp only [u]; linarith) (by omega)
    have ha_ge : (1 / 2 : ℝ) * (trimLog D ^ 2 * u ^ 2) ≤ (trimTargetDeg k D : ℝ) := by
      have hmul : trimLog D ^ 2 * u ^ 2 ≤ trimLog D ^ k * u ^ (5 * k) :=
        mul_le_mul hLk hu_pow (sq_nonneg _) (by positivity)
      linarith
    have hε_exp : Real.sqrt (trimTailEps k D) =
        Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 48)) := by
      rw [trimTailEps_def]
      have hsq : Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 48)) ^ 2 =
          Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 24)) := by
        rw [sq, ← Real.exp_add]
        congr 1; ring
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hexp_le : -((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 48) ≤ -(2 * u) := by
      rw [trimDelta_def]
      have h2u : 2 * u ≤ u ^ 2 / 96 := by
        have hmul : (192 : ℝ) * u ≤ u * u := mul_le_mul_of_nonneg_right hu192 hu_pos.le
        linarith [show u ^ 2 = u * u by ring]
      have hdiv : u ^ 2 / 96 ≤ (trimLog D)⁻¹ ^ 2 * (trimTargetDeg k D : ℝ) / 48 := by
        calc u ^ 2 / 96
            = (trimLog D)⁻¹ ^ 2 * ((1 / 2 : ℝ) * (trimLog D ^ 2 * u ^ 2)) / 48 := by
                field_simp [hL_pos.ne']; norm_num
          _ ≤ (trimLog D)⁻¹ ^ 2 * (trimTargetDeg k D : ℝ) / 48 := by gcongr
      linarith
    have hL_exp : trimLog D = Real.exp u := (Real.exp_log hL_pos).symm
    calc trimLog D * Real.sqrt (trimTailEps k D)
        = Real.exp u * Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 48)) := by
            rw [hL_exp, hε_exp]
      _ ≤ Real.exp u * Real.exp (-(2 * u)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le
      _ = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
      _ = (trimLog D)⁻¹ := by rw [Real.exp_neg, Real.exp_log hL_pos]

/-- For `k ≥ 2`, `trimTailEps k D → 0` as `D → ∞`. -/
theorem tendsto_trimTailEps_atTop (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (trimTailEps k) atTop (𝓝 0) := by
  have hsq : Tendsto (fun D : ℕ ↦ (trimLog D * Real.sqrt (trimTailEps k D)) ^ 2)
      atTop (𝓝 (0 ^ 2)) :=
    (tendsto_trimLog_mul_sqrt_trimTailEps k hk).pow 2
  rw [zero_pow (by decide)] at hsq
  have hzero : Tendsto (fun D : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hsq ?_ ?_
  · exact Eventually.of_forall fun D ↦ (trimTailEps_pos k D).le
  · filter_upwards [tendsto_trimLog_atTop.eventually_ge_atTop 1] with D hL
    have hLsq : 1 ≤ trimLog D ^ 2 := one_le_pow₀ hL
    calc trimTailEps k D
        = 1 * trimTailEps k D := (one_mul _).symm
      _ ≤ trimLog D ^ 2 * trimTailEps k D :=
          mul_le_mul_of_nonneg_right hLsq (trimTailEps_pos k D).le
      _ = (trimLog D * Real.sqrt (trimTailEps k D)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (trimTailEps_pos k D).le]

/-- For `k ≥ 2` and `c ≥ 0`, `trimLog D * mrKappa k c D → 0` as `D → ∞`. -/
theorem tendsto_trimLog_mul_mrKappa (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    Tendsto (fun D : ℕ ↦ trimLog D * mrKappa k c D) atTop (𝓝 0) := by
  have hzero : Tendsto (fun D : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  let C : ℝ := 4 * c * (((6 * k + 1 : ℕ) : ℝ) ^ 4)
  have hupper : Tendsto (fun D : ℕ ↦ C * (Real.log (trimLog D))⁻¹) atTop (𝓝 0) := by
    have hmul : Tendsto (fun D : ℕ ↦ C * (Real.log (trimLog D))⁻¹) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_inv_atTop_zero.comp tendsto_log_trimLog_atTop).congr fun _ ↦ rfl)
    simpa only [mul_zero] using hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hupper ?_ ?_
  · filter_upwards [tendsto_trimLog_atTop.eventually_ge_atTop 1] with D hL
    exact mul_nonneg (by linarith) (mrKappa_nonneg k hc D)
  · filter_upwards [eventually_trimTargetDeg_sandwich k hk] with D ⟨hL, hLL, hhalf, hle, ha2⟩
    let L : ℝ := trimLog D
    let u : ℝ := Real.log L
    have hL_pos : 0 < L := by change 4 ≤ L at hL; linarith
    have hu_pos : 0 < u := by change 2 ≤ u at hLL; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkinv_nonneg : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
    have hkinv_le1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k))
    have hδ0 : 0 ≤ trimDelta D := trimDelta_nonneg D
    have hδ1 : trimDelta D ≤ 1 := by
      rw [trimDelta_def]
      exact (inv_le_one_of_one_le₀ (by change 4 ≤ trimLog D at hL; linarith)).trans le_rfl
    have h1δ_le2 : (1 + trimDelta D) ^ (1 - (k : ℝ)⁻¹) ≤ 2 := by
      have h1 : (1 + trimDelta D) ^ (1 - (k : ℝ)⁻¹) ≤ (2 : ℝ) ^ (1 - (k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have h2 : (2 : ℝ) ^ (1 - (k : ℝ)⁻¹) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      simpa only [Real.rpow_one] using h1.trans h2
    have hbase_pos : 0 < (1 / 2 : ℝ) * (L ^ k * u ^ (5 * k)) := by positivity
    have harpow : (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹) ≤
        2 * L⁻¹ * (u ^ 5)⁻¹ := by
      have hstep1 : (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹) ≤
          ((1 / 2 : ℝ) * (L ^ k * u ^ (5 * k))) ^ (-(k : ℝ)⁻¹) :=
        Real.rpow_le_rpow_of_nonpos hbase_pos hhalf (neg_nonpos.mpr hkinv_nonneg)
      have hhalf_pow : (1 / 2 : ℝ) ^ (-(k : ℝ)⁻¹) ≤ 2 := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        have hle2 : (2 : ℝ) ^ (k : ℝ)⁻¹ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hkinv_le1
        simpa only [Real.rpow_one] using hle2
      have hL_pow : (L ^ k) ^ (-(k : ℝ)⁻¹) = L⁻¹ := by
        rw [← Real.rpow_natCast L k, ← Real.rpow_mul hL_pos.le,
          mul_neg, mul_inv_cancel₀ hk_pos.ne', Real.rpow_neg_one]
      have hu_pow : (u ^ (5 * k)) ^ (-(k : ℝ)⁻¹) = (u ^ 5)⁻¹ := by
        rw [← Real.rpow_natCast u (5 * k), ← Real.rpow_mul hu_pos.le]
        have hexp : ((5 * k : ℕ) : ℝ) * -(k : ℝ)⁻¹ = -(5 : ℕ) := by
          push_cast
          field_simp [hk_pos.ne']
        rw [hexp, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (pow_nonneg hL_pos.le _) (pow_nonneg hu_pos.le _),
        hL_pow, hu_pow] at hstep1
      calc (trimTargetDeg k D : ℝ) ^ (-(k : ℝ)⁻¹)
          ≤ (1 / 2 : ℝ) ^ (-(k : ℝ)⁻¹) * (L⁻¹ * (u ^ 5)⁻¹) := hstep1
        _ ≤ 2 * (L⁻¹ * (u ^ 5)⁻¹) := by gcongr
        _ = 2 * L⁻¹ * (u ^ 5)⁻¹ := by ring
    have hlog4 : Real.log (trimDegThreshold k D) ^ 4 ≤
        (((6 * k + 1 : ℕ) : ℝ) ^ 4) * u ^ 4 := by
      have ha_pos : (0 : ℝ) < (trimTargetDeg k D : ℝ) := by
        exact_mod_cast (by omega : 0 < trimTargetDeg k D)
      have hτ1 : 1 ≤ trimDegThreshold k D := by
        rw [trimDegThreshold_def]
        have ha1 : (1 : ℝ) ≤ (trimTargetDeg k D : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ trimTargetDeg k D)
        nlinarith
      have hτ_le : trimDegThreshold k D ≤ L ^ (6 * k + 1) := by
        rw [trimDegThreshold_def]
        have hu_le_L : u ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
        have h2_le_L : 2 ≤ L := by change 4 ≤ L at hL; linarith
        calc (1 + trimDelta D) * (trimTargetDeg k D : ℝ)
            ≤ 2 * (L ^ k * u ^ (5 * k)) := mul_le_mul (by linarith) hle ha_pos.le (by norm_num)
          _ ≤ L * (L ^ k * L ^ (5 * k)) := by
              refine mul_le_mul h2_le_L (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hu_pos.le hu_le_L _) (by positivity)) (by positivity) hL_pos.le
          _ = L ^ (6 * k + 1) := by
              rw [← pow_add, ← pow_succ']
              congr 1; omega
      have hlog_nn : 0 ≤ Real.log (trimDegThreshold k D) := Real.log_nonneg hτ1
      have hlog_le : Real.log (trimDegThreshold k D) ≤ ((6 * k + 1 : ℕ) : ℝ) * u := by
        calc Real.log (trimDegThreshold k D)
            ≤ Real.log (L ^ (6 * k + 1)) := Real.log_le_log (by linarith) hτ_le
          _ = ((6 * k + 1 : ℕ) : ℝ) * u := by rw [Real.log_pow]
      have h4 := pow_le_pow_left₀ hlog_nn hlog_le 4
      simpa only [mul_pow] using h4
    have hk_le : mrKappa k c D ≤ c * 2 * (2 * L⁻¹ * (u ^ 5)⁻¹) *
        ((((6 * k + 1 : ℕ) : ℝ) ^ 4) * u ^ 4) := by
      rw [mrKappa_def]
      have hlog_nn : 0 ≤ Real.log (trimDegThreshold k D) ^ 4 := by
        rw [show Real.log (trimDegThreshold k D) ^ 4 = (Real.log (trimDegThreshold k D) ^ 2) ^ 2
          by ring]
        exact sq_nonneg _
      refine mul_le_mul ?_ hlog4 hlog_nn (by positivity)
      refine mul_le_mul ?_ harpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      exact mul_le_mul_of_nonneg_left h1δ_le2 hc
    calc trimLog D * mrKappa k c D
        ≤ L * (c * 2 * (2 * L⁻¹ * (u ^ 5)⁻¹) * ((((6 * k + 1 : ℕ) : ℝ) ^ 4) * u ^ 4)) :=
          mul_le_mul_of_nonneg_left hk_le hL_pos.le
      _ = C * u⁻¹ := by
          dsimp only [C]
          field_simp [hL_pos.ne', hu_pos.ne']
          ring

/-- For `k ≥ 2` and `c ≥ 0`, `mrKappa k c D → 0` as `D → ∞`. -/
theorem tendsto_mrKappa_atTop (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    Tendsto (mrKappa k c) atTop (𝓝 0) := by
  have hzero : Tendsto (fun D : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero
    (tendsto_trimLog_mul_mrKappa k c hk hc) ?_ ?_
  · exact Eventually.of_forall fun D ↦ mrKappa_nonneg k hc D
  · filter_upwards [tendsto_trimLog_atTop.eventually_ge_atTop 1] with D hL
    calc mrKappa k c D = 1 * mrKappa k c D := (one_mul _).symm
      _ ≤ trimLog D * mrKappa k c D :=
          mul_le_mul_of_nonneg_right hL (mrKappa_nonneg k hc D)

/-- For `k ≥ 2` and `c ≥ 0`, `mrEta k c D → 0` as `D → ∞`. -/
theorem tendsto_mrEta_atTop (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    Tendsto (mrEta k c) atTop (𝓝 0) := by
  have hnum : Tendsto (fun D : ℕ ↦
      2 * trimDelta D + mrKappa k c D + (k : ℝ) * Real.sqrt (trimTailEps k D)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun D : ℕ ↦ Real.sqrt (trimTailEps k D)) atTop (𝓝 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp (tendsto_trimTailEps_atTop k hk)
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds.mul tendsto_trimDelta_atTop).add
        (tendsto_mrKappa_atTop k c hk hc)).add (tendsto_const_nhds.mul hsqrt)
  have hden : Tendsto (fun D : ℕ ↦ 1 + trimDelta D + mrKappa k c D) atTop (𝓝 1) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds.add tendsto_trimDelta_atTop).add (tendsto_mrKappa_atTop k c hk hc))
  have hdiv : Tendsto (fun D : ℕ ↦
      (2 * trimDelta D + mrKappa k c D + (k : ℝ) * Real.sqrt (trimTailEps k D)) /
        (1 + trimDelta D + mrKappa k c D)) atTop (𝓝 0) := by
    have hd : Tendsto ((fun D : ℕ ↦
        2 * trimDelta D + mrKappa k c D + (k : ℝ) * Real.sqrt (trimTailEps k D)) /
        fun D : ℕ ↦ 1 + trimDelta D + mrKappa k c D) atTop (𝓝 (0 / 1)) :=
      hnum.div hden one_ne_zero
    rw [zero_div] at hd
    exact hd.congr fun _ ↦ rfl
  refine hdiv.congr' (Eventually.of_forall fun D ↦ ?_)
  have hne : 1 + trimDelta D + mrKappa k c D ≠ 0 :=
    (zero_lt_one.trans_le (one_le_one_add_trimDelta_add_mrKappa k hc D)).ne'
  exact (mrEta_eq_add_div hne).symm

/-- For `k ≥ 2` and `c ≥ 0`, `trimLog D * mrEta k c D → 2` as `D → ∞`
(sharpening `\label{eq:etaL}`). -/
theorem tendsto_trimLog_mul_mrEta (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    Tendsto (fun D : ℕ ↦ trimLog D * mrEta k c D) atTop (𝓝 2) := by
  have hδL : Tendsto (fun D : ℕ ↦ trimLog D * trimDelta D) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_trimLog_atTop.eventually_ge_atTop 1] with D hL
    have hL_pos : 0 < trimLog D := by linarith
    rw [trimDelta_def, mul_inv_cancel₀ hL_pos.ne']
  have hnum : Tendsto (fun D : ℕ ↦
      2 * (trimLog D * trimDelta D) + trimLog D * mrKappa k c D +
        (k : ℝ) * (trimLog D * Real.sqrt (trimTailEps k D))) atTop (𝓝 2) := by
    simpa only [mul_one, mul_zero, add_zero] using
      ((tendsto_const_nhds.mul hδL).add (tendsto_trimLog_mul_mrKappa k c hk hc)).add
        (tendsto_const_nhds.mul (tendsto_trimLog_mul_sqrt_trimTailEps k hk))
  have hden : Tendsto (fun D : ℕ ↦ 1 + trimDelta D + mrKappa k c D) atTop (𝓝 1) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds.add tendsto_trimDelta_atTop).add (tendsto_mrKappa_atTop k c hk hc))
  have hdiv : Tendsto (fun D : ℕ ↦
      (2 * (trimLog D * trimDelta D) + trimLog D * mrKappa k c D +
        (k : ℝ) * (trimLog D * Real.sqrt (trimTailEps k D))) /
        (1 + trimDelta D + mrKappa k c D)) atTop (𝓝 2) := by
    have hd : Tendsto ((fun D : ℕ ↦
        2 * (trimLog D * trimDelta D) + trimLog D * mrKappa k c D +
          (k : ℝ) * (trimLog D * Real.sqrt (trimTailEps k D))) /
        fun D : ℕ ↦ 1 + trimDelta D + mrKappa k c D) atTop (𝓝 (2 / 1)) :=
      hnum.div hden one_ne_zero
    rw [div_one] at hd
    exact hd.congr fun _ ↦ rfl
  refine hdiv.congr' (Eventually.of_forall fun D ↦ ?_)
  have hne : 1 + trimDelta D + mrKappa k c D ≠ 0 :=
    (zero_lt_one.trans_le (one_le_one_add_trimDelta_add_mrKappa k hc D)).ne'
  dsimp only
  rw [mrEta_eq_add_div hne]
  ring

/-- Sharp secondary logarithmic expansion `\label{eq:loga}`:
`log (trimTargetDeg k D) - (k * log (trimLog D) + 5 * k * log (log (trimLog D))) → 0`. -/
theorem tendsto_log_trimTargetDeg_sub (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun D : ℕ ↦
      Real.log (trimTargetDeg k D : ℝ) -
        ((k : ℝ) * Real.log (trimLog D) +
          (5 * k : ℝ) * Real.log (Real.log (trimLog D)))) atTop (𝓝 0) := by
  let x : ℕ → ℝ := fun D ↦ trimLog D ^ k * Real.log (trimLog D) ^ (5 * k)
  have hx_tendsto : Tendsto x atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨D₀, hD₀⟩ := (tendsto_trimLog_atTop.eventually_ge_atTop (max 2 B)).and
      (tendsto_log_trimLog_atTop.eventually_ge_atTop 1) |>.exists_forall_of_atTop
    refine ⟨D₀, fun D hD ↦ ?_⟩
    obtain ⟨hLB, hLL⟩ := hD₀ D hD
    have hL2 : 2 ≤ trimLog D := (le_max_left 2 B).trans hLB
    have hB : B ≤ trimLog D := (le_max_right 2 B).trans hLB
    have hLk : trimLog D ≤ trimLog D ^ k := le_self_pow₀ (by linarith) (by omega)
    have hLLk : 1 ≤ Real.log (trimLog D) ^ (5 * k) := one_le_pow₀ hLL
    calc B ≤ trimLog D := hB
      _ ≤ trimLog D ^ k := hLk
      _ = trimLog D ^ k * 1 := (mul_one _).symm
      _ ≤ trimLog D ^ k * Real.log (trimLog D) ^ (5 * k) :=
          mul_le_mul_of_nonneg_left hLLk (by positivity)
  have hratio : Tendsto (fun D : ℕ ↦ (trimTargetDeg k D : ℝ) / x D) atTop (𝓝 1) := by
    have hone : Tendsto (fun D : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hlow : Tendsto (fun D : ℕ ↦ 1 - (x D)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun D : ℕ ↦ (x D)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp hx_tendsto).congr fun _ ↦ rfl
      simpa only [sub_zero] using hone.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hone ?_ ?_
    · filter_upwards [eventually_trimTargetDeg_sandwich k hk] with D ⟨hL, hLL, _, _, _⟩
      have hx_pos : 0 < x D := by
        dsimp only [x]
        exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
      have hfloor : x D - 1 < (trimTargetDeg k D : ℝ) := by
        rw [trimTargetDeg_def]; linarith [Nat.lt_floor_add_one (x D)]
      calc 1 - (x D)⁻¹ = (x D - 1) / x D := by field_simp [hx_pos.ne']
        _ ≤ (trimTargetDeg k D : ℝ) / x D := div_le_div_of_nonneg_right hfloor.le hx_pos.le
    · filter_upwards [eventually_trimTargetDeg_sandwich k hk] with D ⟨hL, hLL, _, hle, _⟩
      have hx_pos : 0 < x D := by
        dsimp only [x]
        exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
      exact (div_le_one hx_pos).mpr hle
  have hlog_ratio :
      Tendsto (fun D : ℕ ↦ Real.log ((trimTargetDeg k D : ℝ) / x D)) atTop (𝓝 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hcomp
    exact hcomp
  refine hlog_ratio.congr' ?_
  filter_upwards [eventually_trimTargetDeg_sandwich k hk] with D ⟨hL, hLL, _, _, ha2⟩
  have hL_pos : 0 < trimLog D := by linarith
  have hLL_pos : 0 < Real.log (trimLog D) := by linarith
  have ha_pos : (0 : ℝ) < (trimTargetDeg k D : ℝ) := by
    exact_mod_cast (by omega : 0 < trimTargetDeg k D)
  have hx_pos : 0 < x D := by dsimp only [x]; positivity
  rw [Real.log_div ha_pos.ne' hx_pos.ne']
  dsimp only [x]
  rw [Real.log_mul (pow_pos hL_pos _).ne' (pow_pos hLL_pos _).ne', Real.log_pow, Real.log_pow]
  push_cast
  rfl

/-- Leading logarithmic ratio `\label{eq:loga}`:
`Real.log (trimTargetDeg k D : ℝ) / Real.log (trimLog D) → (k : ℝ)` as `D → ∞`. -/
theorem tendsto_log_trimTargetDeg_div (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun D : ℕ ↦ Real.log (trimTargetDeg k D : ℝ) / Real.log (trimLog D))
      atTop (𝓝 (k : ℝ)) := by
  let g : ℕ → ℝ := fun D ↦
    Real.log (trimTargetDeg k D : ℝ) -
      ((k : ℝ) * Real.log (trimLog D) + (5 * k : ℝ) * Real.log (Real.log (trimLog D)))
  have hg_div : Tendsto (fun D : ℕ ↦ g D / Real.log (trimLog D)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun D : ℕ ↦ g D * (Real.log (trimLog D))⁻¹) atTop (𝓝 (0 * 0)) :=
      (tendsto_log_trimTargetDeg_sub k hk).mul
        ((tendsto_inv_atTop_zero.comp tendsto_log_trimLog_atTop).congr fun _ ↦ rfl)
    simpa only [div_eq_mul_inv, mul_zero] using hmul
  have hll_div :
      Tendsto (fun D : ℕ ↦ Real.log (Real.log (trimLog D)) / Real.log (trimLog D))
        atTop (𝓝 0) :=
    tendsto_log_div_self_atTop.comp tendsto_log_trimLog_atTop
  have hsum : Tendsto (fun D : ℕ ↦
      (k : ℝ) + (5 * k : ℝ) * (Real.log (Real.log (trimLog D)) / Real.log (trimLog D)) +
        g D / Real.log (trimLog D)) atTop (𝓝 (k : ℝ)) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hll_div)).add hg_div)
  refine hsum.congr' ?_
  filter_upwards [tendsto_log_trimLog_atTop.eventually_ge_atTop 1] with D hu
  have hu_pos : 0 < Real.log (trimLog D) := by linarith
  dsimp only [g]
  field_simp [hu_pos.ne']
  ring

/-- Eventually as `D → ∞`, `mrEta k c D ∈ (0, 1)`. -/
theorem eventually_mrEta_mem_Ioo (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    ∀ᶠ D : ℕ in atTop, 0 < mrEta k c D ∧ mrEta k c D < 1 := by
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_mrEta_atTop k c hk hc).eventually_lt_const zero_lt_one] with D hD2 hη1
  exact ⟨mrEta_pos k hc hD2, hη1⟩

/-- Combined large-degree threshold:
for `k ≥ 2` and `c ≥ 0`, there exists `D₀ ≥ 3` such that all parameter bounds of
`eventually_trimParams_valid` hold alongside `0 < mrEta k c D < 1`,
`0 < 1 - trimDelta D - k √ε_D`, and `1 / 2 ≤ 1 - exp (-δ² a / 2) - √ε_D`. -/
theorem eventually_trim_good_lower_bounds (k : ℕ) (c : ℝ) (hk : 2 ≤ k) (hc : 0 ≤ c) :
    ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      2 ≤ trimTargetDeg k D ∧
      trimSampleProb k D < 1 ∧
      0 < trimDelta D ∧
      trimDelta D < 1 ∧
      2 ≤ trimDelta D * (trimTargetDeg k D : ℝ) ∧
      1 ≤ trimDelta D * (trimTargetDeg k D : ℝ) ∧
      (trimTargetDeg k D : ℝ) / 2 ≤ ((D - 1 : ℕ) : ℝ) * trimSampleProb k D ∧
      0 < mrEta k c D ∧
      mrEta k c D < 1 ∧
      0 < 1 - trimDelta D - (k : ℝ) * Real.sqrt (trimTailEps k D) ∧
      1 / 2 ≤
        1 - Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 2)) -
          Real.sqrt (trimTailEps k D) := by
  obtain ⟨D₁, hD₁_ge3, hD₁⟩ := eventually_trimParams_valid k hk
  have hsqrt_tendsto : Tendsto (fun D : ℕ ↦ Real.sqrt (trimTailEps k D)) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp (tendsto_trimTailEps_atTop k hk)
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  have hexp_half :
      Tendsto (fun D : ℕ ↦ Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 2)))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_trimTailEps_atTop k hk) ?_ ?_
    · exact Eventually.of_forall fun D ↦ (Real.exp_pos _).le
    · refine Eventually.of_forall fun D ↦ Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) := by positivity
      linarith
  have hgood_tendsto : Tendsto (fun D : ℕ ↦
      1 - Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 2)) -
        Real.sqrt (trimTailEps k D)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hexp_half).sub hsqrt_tendsto
  have hhalf_ev : ∀ᶠ D : ℕ in atTop,
      1 / 2 ≤
        1 - Real.exp (-((trimDelta D) ^ 2 * (trimTargetDeg k D : ℝ) / 2)) -
          Real.sqrt (trimTailEps k D) :=
    hgood_tendsto.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨D₂, hD₂⟩ :=
    ((eventually_mrEta_mem_Ioo k c hk hc).and hhalf_ev).exists_forall_of_atTop
  refine ⟨max D₁ D₂, hD₁_ge3.trans (le_max_left D₁ D₂), fun D hD ↦ ?_⟩
  obtain ⟨ha2, hp1, hδ0, hδ1, hδa2, hδa1, hμ'⟩ := hD₁ D ((le_max_left D₁ D₂).trans hD)
  obtain ⟨⟨hη0, hη1⟩, hhalf⟩ := hD₂ D ((le_max_right D₁ D₂).trans hD)
  have hpos_factor : 0 < 1 - trimDelta D - (k : ℝ) * Real.sqrt (trimTailEps k D) :=
    (mrEta_lt_one_iff k hc D).mp hη1
  exact ⟨ha2, hp1, hδ0, hδ1, hδa2, hδa1, hμ', hη0, hη1, hpos_factor, hhalf⟩

end Asymptotics

/-! ### 4. Large Matching Inside the Sample -/

section LargeMatching

/-- Conditional under standard Lean axioms form of `\label{lem:largematching}`: given `k ≥ 2`,
`c ≥ 0`, and a Molloy--Reed matching lower bound `hMR`, there exists `D₀ ≥ 3` (depending only on
`k` and `c`) such that for all `D ≥ D₀`, the trimmed random subhypergraph yields a matching of
`H` of size at least `mrTargetSize k c D (#H.edges)` with probability at least `1 / 2`,
uniformly over all nonempty linear `k`-uniform hypergraphs `H` of maximum degree `D`. -/
theorem prob_exists_matching_trimmed_ge_half_of_bound.{u} (k : ℕ) (c : ℝ) (hk : 2 ≤ k)
    (hc : 0 ≤ c)
    (hMR : ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : UniformHypergraph k V)
      {T : ℝ}, G.edges.Nonempty → 1 ≤ k → G.IsLinear → (G.maxDegree : ℝ) ≤ T → 1 ≤ T →
        ∃ M ⊆ G.edges, (M : Set (Finset V)).PairwiseDisjoint id ∧
          (#G.edges : ℝ) / molloyReedPsi k c T ≤ (#M : ℝ)) :
    ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      0 < mrEta k c D ∧
      mrEta k c D < 1 ∧
      0 < trimSampleProb k D ∧
      trimSampleProb k D < 1 ∧
      2 ≤ trimTargetDeg k D ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
        H.edges.Nonempty → H.IsLinear → H.maxDegree = D →
          1 / 2 ≤ (sampleMeasure H (trimSampleProbUnit k D)).real
            {ω | ∃ M ∈ matchingsFinset H,
              mrTargetSize k c D (#H.edges) ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω} := by
  obtain ⟨D₀, hD₀_ge3, hvalid⟩ := eventually_trim_good_lower_bounds k c hk hc
  refine ⟨D₀, hD₀_ge3, fun D hD ↦ ?_⟩
  obtain ⟨ha2, hp1, hδ0, hδ1, hδa2, _, hμ', hη0, hη1, hpos_factor, hhalf⟩ := hvalid D hD
  have hD3 : 3 ≤ D := hD₀_ge3.trans hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have ha_pos : (0 : ℝ) < (trimTargetDeg k D : ℝ) := by
    exact_mod_cast (by omega : 0 < trimTargetDeg k D)
  have hp0 : 0 < trimSampleProb k D := by
    rw [trimSampleProb_def]; exact div_pos ha_pos hD_pos
  refine ⟨hη0, hη1, hp0, hp1, ha2, fun {V} _ _ _ H hne hlin hmax ↦ ?_⟩
  set P : Measure (↥H.edges → Bool) := sampleMeasure H (trimSampleProbUnit k D)
  let target : Set (↥H.edges → Bool) :=
    {ω | ∃ M ∈ matchingsFinset H,
      mrTargetSize k c D (#H.edges) ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω}
  have hgood_half : 1 / 2 ≤ P.real (goodTrimEvent H D) := by
    have hcompl_eq : P.real (goodTrimEvent H D) = 1 - P.real (goodTrimEvent H D)ᶜ := by
      have hc_eq := probReal_compl_eq_one_sub (μ := P) (measurableSet_goodTrimEvent H D)
      linarith
    have hcompl_le := prob_compl_goodTrimEvent_le hk hne hmax ha2 hp1 hδ0 hδ1 hδa2 hμ'
    linarith
  have hsub : goodTrimEvent H D ⊆ target := by
    intro ω hω
    let G : UniformHypergraph k V := trimmedHypergraph H D ω
    have hG_card := card_edges_trimmedHypergraph_ge_of_mem hω
    have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    have hG_pos : (0 : ℝ) < (#G.edges : ℝ) := by
      have hlhs_pos : 0 < trimSampleProb k D * (#H.edges : ℝ) *
          (1 - trimDelta D - (k : ℝ) * Real.sqrt (trimTailEps k D)) :=
        mul_pos (mul_pos hp0 hE_pos) hpos_factor
      exact hlhs_pos.trans_le hG_card
    have hG_ne : G.edges.Nonempty := Finset.card_pos.mp (by exact_mod_cast hG_pos)
    have hG_lin : G.IsLinear := isLinear_trimmedHypergraph hlin D ω
    have hG_max : (G.maxDegree : ℝ) ≤ trimDegThreshold k D :=
      maxDegree_trimmedHypergraph_le H (by omega : 2 ≤ D) ω
    have hτ1 : 1 ≤ trimDegThreshold k D := by
      rw [trimDegThreshold_def]
      have ha1 : (1 : ℝ) ≤ (trimTargetDeg k D : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ trimTargetDeg k D)
      nlinarith
    obtain ⟨M, hMG, hMdisj, hMcard⟩ := hMR G hG_ne (by omega : 1 ≤ k) hG_lin hG_max hτ1
    have hM_mem : M ∈ matchingsFinset H :=
      mem_matchingsFinset_iff.mpr ⟨hMG.trans (trimmedHypergraph_edges_subset_edges H D ω), hMdisj⟩
    have hM_samp : M ⊆ sampledEdges H ω :=
      hMG.trans (trimmedHypergraph_edges_subset_sampledEdges H D ω)
    have hden_pos : 0 < 1 + trimDelta D + mrKappa k c D :=
      zero_lt_one.trans_le (one_le_one_add_trimDelta_add_mrKappa k hc D)
    have hs_le : mrTargetSize k c D (#H.edges) ≤
        (#G.edges : ℝ) / molloyReedPsi k c (trimDegThreshold k D) := by
      rw [molloyReedPsi_trimDegThreshold_eq c ha_pos, mrTargetSize_def, mrEta_def]
      have hid : (1 - (1 - (1 - trimDelta D - (k : ℝ) * Real.sqrt (trimTailEps k D)) /
            (1 + trimDelta D + mrKappa k c D))) * ((#H.edges : ℝ) / (D : ℝ)) =
          (trimSampleProb k D * (#H.edges : ℝ) *
            (1 - trimDelta D - (k : ℝ) * Real.sqrt (trimTailEps k D))) /
            ((trimTargetDeg k D : ℝ) * (1 + trimDelta D + mrKappa k c D)) := by
        rw [trimSampleProb_def]
        field_simp [hD_pos.ne', ha_pos.ne', hden_pos.ne']
        ring
      rw [hid]
      exact div_le_div_of_nonneg_right hG_card (mul_pos ha_pos hden_pos).le
    exact ⟨M, hM_mem, hs_le.trans hMcard, hM_samp⟩
  exact hgood_half.trans (measureReal_mono hsub (measure_ne_top P target))

/-- **Large matching in the trimmed sample**: for every `k ≥ 2`,
there exist `c ≥ 0` (from the Molloy--Reed bound) and `D₀ ≥ 3` such that for every `D ≥ D₀` and
every nonempty linear `k`-uniform hypergraph `H` on `V : Type u` with `H.maxDegree = D`, the
trimmed Bernoulli sample at density `trimSampleProbUnit k D` contains a matching of `H` of size
at least `mrTargetSize k c D (#H.edges)` with probability at least `1 / 2`. -/
theorem prob_exists_matching_trimmed_ge_half.{u} (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        0 < mrEta k c D ∧
        mrEta k c D < 1 ∧
        0 < trimSampleProb k D ∧
        trimSampleProb k D < 1 ∧
        2 ≤ trimTargetDeg k D ∧
        ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (H : UniformHypergraph k V),
          H.edges.Nonempty → H.IsLinear → H.maxDegree = D →
            1 / 2 ≤ (sampleMeasure H (trimSampleProbUnit k D)).real
              {ω | ∃ M ∈ matchingsFinset H,
                mrTargetSize k c D (#H.edges) ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω} := by
  obtain ⟨c, hc, hMR⟩ := molloyReed_exists_isEdgeMatching_card_ge.{u} k
  exact ⟨c, hc, prob_exists_matching_trimmed_ge_half_of_bound k c hk hc hMR⟩

end LargeMatching

/-! ### 5. Joint Non-Vacuity Witness on `affineLineHypergraph` -/

section Witnesses

/-- **Joint non-vacuity witness**: for every `k ≥ 2`, there exist `c ≥ 0` and `D₀ ≥ 3` such that
for every `D ≥ D₀`, a prime `q ≥ max k D` yields a `D`-regular linear `k`-uniform hypergraph
`affineLineHypergraph` on `Fin k × ZMod q` satisfying every hypothesis and conclusion of
`prob_exists_matching_trimmed_ge_half`. -/
theorem exists_affineLineHypergraph_coloringMatching_witness (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        ∃ (m : ℕ) (hq : Nat.Prime (m + 1)) (hkq : k ≤ m + 1) (hd : 1 ≤ D) (hdq : D ≤ m + 1),
          let H := affineLineHypergraph k D (m + 1) hq hk hkq hd hdq
          H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v, H.degree v = D) ∧
            @maxDegree k (Fin k × ZMod (m + 1)) inferInstance inferInstance
              ⟨(⟨0, by omega⟩, 0)⟩ H = D ∧
            0 < mrEta k c D ∧ mrEta k c D < 1 ∧
            0 < trimSampleProb k D ∧ trimSampleProb k D < 1 ∧
            2 ≤ trimTargetDeg k D ∧
            1 / 2 ≤ (sampleMeasure H (trimSampleProbUnit k D)).real
              {ω | ∃ M ∈ matchingsFinset H,
                mrTargetSize k c D (#H.edges) ≤ (#M : ℝ) ∧ M ⊆ sampledEdges H ω} := by
  obtain ⟨c, hc, D₀, hD₀_ge3, hmain⟩ := prob_exists_matching_trimmed_ge_half.{0} k hk
  refine ⟨c, hc, D₀, hD₀_ge3, fun D hD ↦ ?_⟩
  obtain ⟨hη0, hη1, hp0, hp1, ha2, hprob⟩ := hmain D hD
  obtain ⟨q, hmax, hq_prime⟩ := Nat.exists_infinite_primes (max k D)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_prime.ne_zero
  have hkq : k ≤ m + 1 := (le_max_left k D).trans hmax
  have hd : 1 ≤ D := by omega
  have hdq : D ≤ m + 1 := (le_max_right k D).trans hmax
  have hk0 : NeZero k := ⟨by omega⟩
  let H := affineLineHypergraph k D (m + 1) hq_prime hk hkq hd hdq
  have hne : H.edges.Nonempty := by
    rw [← Finset.card_pos, card_edges_affineLineHypergraph]
    exact Nat.mul_pos hd hq_prime.pos
  have hlin : H.IsLinear := isLinear_affineLineHypergraph k D (m + 1) hq_prime hk hkq hd hdq
  have hdeg : ∀ v, H.degree v = D := degree_affineLineHypergraph k D (m + 1) hq_prime hk hkq hd hdq
  have hmax_deg : H.maxDegree = D := le_antisymm
    (H.maxDegree_le_of_forall_degree_le fun v ↦ (hdeg v).le)
    ((hdeg (0, 0)).symm.trans_le (H.degree_le_maxDegree (0, 0)))
  exact ⟨m, hq_prime, hkq, hd, hdq, hne, hlin, hdeg, hmax_deg,
    hη0, hη1, hp0, hp1, ha2, hprob H hne hlin hmax_deg⟩

end Witnesses

end Papers.arxiv_2609_26133
