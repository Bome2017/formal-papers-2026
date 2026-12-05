module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2609_30648.BPVETGrowth
public import Papers.arxiv_2609_30648.BPVETTransience
public import Papers.arxiv_2609_30648.CutsetConcentration
public import Papers.arxiv_2609_30648.HalfLineSpeed
public import Papers.arxiv_2609_30648.HalfLineVariance
public import Papers.arxiv_2609_30648.RSSTModel

import PaperLib.Probability.RandomWalk.ElectricalNetwork.NashWilliams
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2609_30648.AppendixLimits
import Papers.arxiv_2609_30648.AppendixLogRaabe
import Papers.arxiv_2609_30648.EnvironmentCascade

/-!
# Sharp Type Dichotomy for Random Walks in Non-Homogeneous Random Environments

Formalizes the recurrence-transience type dichotomy on random spherically symmetric trees
(`RSSTw`), branching processes in varying environments (`BPVETw`), and the non-negative integers
(`ℤ^+`) from Oraby and Telcs (`arXiv:2609.30648v1`), proved under standard Lean axioms.

Corresponds to `main__1_.tex` (`arXiv:2609.30648v1`), Section 2
(lines 137–161) and Section 3 (lines 253–329): Lemma 1 (`\label{leveluniform}`), Theorem 1
(`\label{theorem1}`), Remark 2 (extended-real guards and `⊤ + ⊥` sharpness), Theorem 2
(`\label{theorem2}`), Remarks 3 and 6 (`\label{remSSRT}`), Remark 4(1)–(2), and unconditional
joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Lemma 1 recall, `EReal` well-definedness guards, and asymptotic helpers -/

section GuardsAndHelpers

private lemma ae_prod_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} {p : Ω₁ → Prop} (hp : ∀ᵐ ω₁ ∂P, p ω₁) :
    ∀ᵐ ω : Ω₁ × Ω₂ ∂(P.prod Q), p ω.1 :=
  (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae hp

private lemma ae_prod_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} {p : Ω₂ → Prop} (hp : ∀ᵐ ω₂ ∂Q, p ω₂) :
    ∀ᵐ ω : Ω₁ × Ω₂ ∂(P.prod Q), p ω.2 :=
  (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae hp

private lemma ae_forall_pos_of_env {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {r : ℕ → Ω → ℝ} (henv : IsRandomWeightEnv Q r) : ∀ᵐ ω ∂Q, ∀ j ≥ 1, 0 < r j ω :=
  ae_all_iff.mpr fun j ↦ by
    by_cases hj : 1 ≤ j
    · exact (henv.ae_pos hj).mono fun _ h _ ↦ h
    · exact .of_forall fun _ h ↦ absurd h hj

/-- **Lemma 1 (`\label{leveluniform}`)**: cutset log-deviation vanishes at `o(log k)` scale
and total cutset conductance has logarithmic exponent `(g : EReal) + α` `(P.prod Q)`-a.s. -/
theorem lemma1_leveluniform
    {Ω_d Ω_w : Type*} [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]
    {P : Measure Ω_d} {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {Z : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ} {g : ℝ} {α : EReal}
    (hZ_pos : ∀ k, ∀ᵐ ω₁ ∂P, 1 ≤ Z k ω₁)
    (hZ : ∀ᵐ ω₁ ∂P, Tendsto (fun k : ℕ ↦ Real.log (Z k ω₁) / Real.log k) atTop (𝓝 g))
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) (hdrift : HasLogDrift Q r α) :
    (∀ᵐ ω ∂(P.prod Q), Tendsto
      (fun k : ℕ ↦ maxCutsetLogDev Q r wRep k (Z k ω.1) ω.2 / Real.log k) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂(P.prod Q), Tendsto (fun k : ℕ ↦
      ((Real.log (∑ ℓ ∈ Finset.Icc 1 (Z k ω.1), wRep k ℓ ω.2) / Real.log k : ℝ) : EReal))
      atTop (𝓝 ((g : EReal) + α))) :=
  ⟨ae_tendsto_maxCutsetLogDev_div_log_zero hZ hrep hA',
    ae_tendsto_log_sum_cutset_div_log hZ_pos hZ hrep hA' hdrift⟩

/-- Nonnegativity `0 ≤ g` in `EReal` rules out `g = ⊥`. -/
theorem ereal_ne_bot_of_nonneg {g : EReal} (hg : 0 ≤ g) : g ≠ ⊥ := by
  rintro rfl; exact absurd hg (by simp)

/-- Nonnegativity `0 ≤ g` rules out the indeterminate pair `(g, α) = (⊥, ⊤)`. -/
theorem ereal_not_bot_and_top_of_nonneg {g : EReal} (hg : 0 ≤ g) (α : EReal) :
    ¬ (g = ⊥ ∧ α = ⊤) := fun ⟨hbot, _⟩ ↦ ereal_ne_bot_of_nonneg hg hbot

/-- Strict inequality `(1 : EReal) < g + α` rules out the indeterminate pair `(⊤, ⊥)`. -/
theorem ereal_not_top_and_bot_of_one_lt_add {g α : EReal} (hgt : (1 : EReal) < g + α) :
    ¬ (g = ⊤ ∧ α = ⊥) := by rintro ⟨rfl, rfl⟩; simp at hgt

/-- **Remark 2 well-definedness guard** (when `α ≠ ⊥`, e.g. `0 < α` in Theorem 1). -/
theorem ereal_add_wellDefined_of_nonneg_left {g α : EReal} (hg : 0 ≤ g) (hα : α ≠ ⊥) :
    ¬ (g = ⊤ ∧ α = ⊥) ∧ ¬ (g = ⊥ ∧ α = ⊤) :=
  ⟨fun ⟨_, hbot⟩ ↦ hα hbot, ereal_not_bot_and_top_of_nonneg hg α⟩

/-- **Remark 2 well-definedness guard** (in the transience regime `1 < g + α`). -/
theorem ereal_add_wellDefined_of_one_lt_add {g α : EReal} (hg : 0 ≤ g)
    (hgt : (1 : EReal) < g + α) : ¬ (g = ⊤ ∧ α = ⊥) ∧ ¬ (g = ⊥ ∧ α = ⊤) :=
  ⟨ereal_not_top_and_bot_of_one_lt_add hgt, ereal_not_bot_and_top_of_nonneg hg α⟩

/-- **Remark 2 well-definedness guard** (general extended-real sum with `¬ (g = ⊤ ∧ α = ⊥)`). -/
theorem ereal_add_wellDefined_of_guard {g α : EReal} (hg : 0 ≤ g) (hne : ¬ (g = ⊤ ∧ α = ⊥)) :
    ¬ (g = ⊤ ∧ α = ⊥) ∧ ¬ (g = ⊥ ∧ α = ⊤) :=
  ⟨hne, ereal_not_bot_and_top_of_nonneg hg α⟩

private lemma ereal_eq_coe_of_nonneg_of_add_lt_one {g α : EReal} (hg : 0 ≤ g)
    (hne : ¬ (g = ⊤ ∧ α = ⊥)) (hlt : g + α < 1) : ∃ r : ℝ, g = (r : EReal) ∧ 0 ≤ r := by
  induction g using EReal.rec with
  | bot => exact absurd rfl (ereal_ne_bot_of_nonneg hg)
  | coe r => exact ⟨r, rfl, EReal.coe_nonneg.mp hg⟩
  | top =>
    induction α using EReal.rec with
    | bot => exact absurd ⟨rfl, rfl⟩ hne
    | coe a => rw [EReal.top_add_coe] at hlt; exact absurd hlt (by simp)
    | top => rw [EReal.top_add_top] at hlt; exact absurd hlt (by simp)

private lemma exists_real_lt_of_one_lt_coe_add {r : ℝ} {α : EReal}
    (hgt : (1 : EReal) < (r : EReal) + α) : ∃ b : ℝ, 1 - r < b ∧ (b : EReal) < α := by
  induction α using EReal.rec with
  | bot => rw [EReal.add_bot] at hgt; exact absurd hgt (by simp)
  | coe a =>
    rw [← EReal.coe_add, ← EReal.coe_one, EReal.coe_lt_coe_iff] at hgt
    exact ⟨(1 - r + a) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨2 - r, by linarith, EReal.coe_lt_top _⟩

private lemma exists_real_lt_of_ne_bot {α : EReal} (hα : α ≠ ⊥) : ∃ b : ℝ, (b : EReal) < α := by
  induction α using EReal.rec with
  | bot => exact absurd rfl hα
  | coe a => exact ⟨a - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨0, EReal.coe_lt_top 0⟩

private lemma tendsto_coe_add_of_tendsto_ereal {f g : ℕ → ℝ} {γ α : EReal}
    (hf : Tendsto (fun n ↦ (f n : EReal)) atTop (𝓝 γ))
    (hg : Tendsto (fun n ↦ (g n : EReal)) atTop (𝓝 α))
    (hne : ¬ (γ = ⊤ ∧ α = ⊥)) (hne' : ¬ (γ = ⊥ ∧ α = ⊤)) :
    Tendsto (fun n ↦ ((f n + g n : ℝ) : EReal)) atTop (𝓝 (γ + α)) := by
  induction γ using EReal.rec <;> induction α using EReal.rec
  · simp only [EReal.bot_add, EReal.tendsto_coe_nhds_bot_iff] at hf hg ⊢
    rw [tendsto_atTop_atBot]; intro b
    obtain ⟨N₁, h₁⟩ := tendsto_atTop_atBot.mp hf (b / 2)
    obtain ⟨N₂, h₂⟩ := tendsto_atTop_atBot.mp hg (b / 2)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := h₁ n (le_of_max_le_left hn); have h2 := h₂ n (le_of_max_le_right hn); linarith
  · simp only [EReal.bot_add, EReal.tendsto_coe_nhds_bot_iff, EReal.tendsto_coe] at hf hg ⊢
    exact hf.atBot_add hg
  · exact absurd ⟨rfl, rfl⟩ hne'
  · simp only [EReal.add_bot, EReal.tendsto_coe, EReal.tendsto_coe_nhds_bot_iff] at hf hg ⊢
    exact hf.add_atBot hg
  · rw [← EReal.coe_add]
    exact EReal.tendsto_coe.mpr ((EReal.tendsto_coe.mp hf).add (EReal.tendsto_coe.mp hg))
  · simp only [EReal.coe_add_top, EReal.tendsto_coe, EReal.tendsto_coe_nhds_top_iff] at hf hg ⊢
    exact hf.add_atTop hg
  · exact absurd ⟨rfl, rfl⟩ hne
  · simp only [EReal.top_add_coe, EReal.tendsto_coe_nhds_top_iff, EReal.tendsto_coe] at hf hg ⊢
    exact hf.atTop_add hg
  · simp only [EReal.top_add_top, EReal.tendsto_coe_nhds_top_iff] at hf hg ⊢
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨N₁, h₁⟩ := tendsto_atTop_atTop.mp hf (b / 2)
    obtain ⟨N₂, h₂⟩ := tendsto_atTop_atTop.mp hg (b / 2)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := h₁ n (le_of_max_le_left hn); have h2 := h₂ n (le_of_max_le_right hn); linarith

private lemma tendsto_log_mul_div_log_ereal {Z w : ℕ → ℝ} {γ α : EReal}
    (hZ_pos : ∀ k ≥ 1, 0 < Z k) (hw_pos : ∀ k ≥ 1, 0 < w k)
    (hZ : Tendsto (fun k : ℕ ↦ ((Real.log (Z k) / Real.log k : ℝ) : EReal)) atTop (𝓝 γ))
    (hw : Tendsto (fun k : ℕ ↦ ((Real.log (w k) / Real.log k : ℝ) : EReal)) atTop (𝓝 α))
    (hne : ¬ (γ = ⊤ ∧ α = ⊥)) (hne' : ¬ (γ = ⊥ ∧ α = ⊤)) :
    Tendsto (fun k : ℕ ↦ ((Real.log (Z k * w k) / Real.log k : ℝ) : EReal))
      atTop (𝓝 (γ + α)) := by
  refine (tendsto_coe_add_of_tendsto_ereal hZ hw hne hne').congr'
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  dsimp only; rw [Real.log_mul (hZ_pos k hk).ne' (hw_pos k hk).ne', add_div]

private lemma eventually_mul_log_lt_of_tendsto_ereal {f : ℕ → ℝ} {α : EReal} {b : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ ((f k / Real.log k : ℝ) : EReal)) atTop (𝓝 α))
    (hbα : (b : EReal) < α) : ∀ᶠ k : ℕ in atTop, b * Real.log k < f k := by
  induction α using EReal.rec with
  | bot => exact absurd hbα (by simp)
  | coe a =>
    filter_upwards [eventually_ge_atTop 2, (EReal.tendsto_coe.mp hf).eventually
      (lt_mem_nhds (EReal.coe_lt_coe_iff.mp hbα))] with k hk hlt
    exact (lt_div_iff₀ (Real.log_pos (by exact_mod_cast hk))).mp hlt
  | top =>
    filter_upwards [eventually_ge_atTop 2,
      (EReal.tendsto_coe_nhds_top_iff.mp hf).eventually_gt_atTop b] with k hk hgt
    exact (lt_div_iff₀ (Real.log_pos (by exact_mod_cast hk))).mp hgt

private lemma eventually_rpow_le_of_tendsto_log {f : ℕ → ℝ} {c : ℝ} (hf_pos : ∀ k ≥ 1, 0 < f k)
    (hlim : Tendsto (fun k : ℕ ↦ Real.log (f k) / Real.log k) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (c - ε) ≤ f k := by
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (lt_mem_nhds (by linarith : c - ε < c))]
    with k hk hlt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hk_pos, mul_comm]
  exact (Real.exp_le_exp.mpr
    ((lt_div_iff₀ (Real.log_pos (by exact_mod_cast hk))).mp hlt).le).trans_eq
    (Real.exp_log (hf_pos k (by omega)))

private lemma tendsto_log_rpow_ereal (b : ℝ) :
    Tendsto (fun k : ℕ ↦ ((Real.log ((k : ℝ) ^ b) / Real.log k : ℝ) : EReal))
      atTop (𝓝 (b : EReal)) := by
  refine EReal.tendsto_coe.mpr (tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono
    fun k hk ↦ ?_))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  dsimp only
  rw [Real.log_rpow hk_pos, mul_div_cancel_right₀ _ (Real.log_pos (by exact_mod_cast hk)).ne']

private lemma not_summable_inv_of_tendsto_log_div_lt_one {f : ℕ → ℝ} {L : EReal}
    (hf_pos : ∀ k ≥ 1, 0 < f k) (hL : L < 1)
    (hlim : Tendsto (fun n : ℕ ↦ ((Real.log (f n) / Real.log n : ℝ) : EReal)) atTop (𝓝 L)) :
    ¬ Summable (fun k : ℕ ↦ (f (k + 1))⁻¹) := by
  have hnegL : (-1 : EReal) < -L := by
    rw [show (-1 : EReal) = -(1 : EReal) by rfl, EReal.neg_lt_neg_iff]; exact hL
  have hlim' : Tendsto (fun n : ℕ ↦ ((Real.log ((f n)⁻¹) / Real.log n : ℝ) : EReal))
      atTop (𝓝 (-L)) :=
    hlim.neg.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
      dsimp only; rw [Real.log_inv, neg_div, EReal.coe_neg])
  have hpart := (tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one_ereal
    ((eventually_ge_atTop 1).mono fun n hn ↦ inv_pos.mpr (hf_pos n hn)) hnegL hlim').1
  intro hsumm
  have hbdd : ∀ n : ℕ, partialSum1 (fun k ↦ (f k)⁻¹) n ≤ ∑' k : ℕ, (f (k + 1))⁻¹ := fun n ↦ by
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, (f k)⁻¹ = ∑ k ∈ Finset.range n, (f (k + 1))⁻¹ := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    rw [partialSum1_apply, hsum_eq]
    exact hsumm.sum_le_tsum (Finset.range n) fun k _ ↦ inv_nonneg.mpr (hf_pos (k + 1) (by omega)).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpart.eventually_gt_atTop (∑' k : ℕ, (f (k + 1))⁻¹))
  linarith [hN N le_rfl, hbdd N]

private lemma summable_inv_mul_of_tendsto_log_div_gt_one {f g : ℕ → ℝ} {γ α : EReal}
    (hf_pos : ∀ k ≥ 1, 0 < f k) (hg_pos : ∀ k ≥ 1, 0 < g k)
    (hf : Tendsto (fun n ↦ ((Real.log (f n) / Real.log n : ℝ) : EReal)) atTop (𝓝 γ))
    (hg : Tendsto (fun n ↦ ((Real.log (g n) / Real.log n : ℝ) : EReal)) atTop (𝓝 α))
    (hne' : ¬ (γ = ⊥ ∧ α = ⊤)) (hgt : (1 : EReal) < γ + α) :
    Summable (fun k : ℕ ↦ 1 / (f (k + 1) * g (k + 1))) := by
  have hsum_lim : Tendsto (fun n : ℕ ↦
      ((Real.log (1 / (f n * g n)) / Real.log n : ℝ) : EReal)) atTop (𝓝 (-(γ + α))) := by
    refine (tendsto_coe_add_of_tendsto_ereal hf hg
      (ereal_not_top_and_bot_of_one_lt_add hgt) hne').neg.congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    rw [← EReal.coe_neg, one_div, Real.log_inv, Real.log_mul (hf_pos n hn).ne' (hg_pos n hn).ne']
    congr 1; ring
  have hnegL : -(γ + α) < (-1 : EReal) := by
    rw [show (-1 : EReal) = -(1 : EReal) by rfl, EReal.neg_lt_neg_iff]; exact hgt
  exact (summable_and_tendsto_log_tailSum1_div_of_lt_neg_one_ereal
    (fun n hn ↦ (one_div_pos.mpr (mul_pos (hf_pos n hn) (hg_pos n hn))).le) hnegL hsum_lim).1

end GuardsAndHelpers

/-! ### 2. Theorem 1 (`\label{theorem1}`) and Remark 2: Type dichotomy for `RSSTw` -/

section RSSTTypeDichotomy

variable {Ω_d Ω_w : Type*} [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]

private lemma isRecurrent_rsstConductance_of_cutset_tendsto
    {deg : ℕ → ℕ} (hdeg1 : ∀ n, 1 ≤ deg n) {w : ℕ → ℕ → ℝ≥0}
    (hw_pos : ∀ k ≥ 1, ∀ ℓ ∈ Finset.Icc 1 (rsstGenSize deg k), 0 < w k ℓ)
    {L : EReal} (hL : L < 1)
    (hlim : Tendsto (fun k : ℕ ↦
      ((Real.log (∑ ℓ ∈ Finset.Icc 1 (rsstGenSize deg k), (w k ℓ : ℝ)) / Real.log k : ℝ) : EReal))
      atTop (𝓝 L)) :
    (infConductanceKernel (rsstConductance deg w)).IsRecurrent (.root deg) := by
  have : Infinite (SphericallySymmetricVertex deg) :=
    infinite_sphericallySymmetricVertex_of_pos hdeg1
  have hC_pos : ∀ k ≥ 1, 0 < ∑ ℓ ∈ Finset.Icc 1 (rsstGenSize deg k), (w k ℓ : ℝ) := fun k hk ↦
    Finset.sum_pos (fun ℓ hℓ ↦ NNReal.coe_pos.mpr (hw_pos k hk ℓ hℓ))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_rsstGenSize fun i _ ↦ hdeg1 i⟩⟩
  refine isRecurrent_of_not_summable_inv_levelCutConductance
    (isTree_sphericallySymmetricTree deg) (.root deg) (isLocallyFiniteConductance_rsst deg w)
    (connected_conductanceSupportGraph_rsst deg w hw_pos)
    (fun _ _ h ↦ rsstConductance_supp_le deg w h) ?_
  simpa only [levelCutConductance_rsst deg w] using
    not_summable_inv_of_tendsto_log_div_lt_one hC_pos hL hlim

/-- **Recurrence regime of Theorem 1 / Remark 2 for `RSSTw`**: if `γ + α < 1` (with
`¬ (γ = ⊤ ∧ α = ⊥)`), the random walk on `RSSTw` is recurrent `(P.prod Q)`-almost surely. -/
theorem rsst_rwre_isRecurrent_of_add_lt_one
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {γ α : EReal} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    (hRSST : IsRSST P dPlus D) (hγ : HasRSSTLogGrowth P dPlus γ)
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) (hdrift : HasLogDrift Q r α)
    (hne : ¬ (γ = ⊤ ∧ α = ⊥)) (hlt : γ + α < 1) :
    ∀ᵐ ω ∂(P.prod Q), (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω.1)
      (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsRecurrent (.root _) := by
  obtain ⟨g, rfl, _⟩ :=
    ereal_eq_coe_of_nonneg_of_add_lt_one (nonneg_of_hasRSSTLogGrowth hRSST hγ) hne hlt
  have hZ_pos : ∀ k, ∀ᵐ ω₁ ∂P, 1 ≤ rsstGenSize (fun n ↦ dPlus n ω₁) k := fun k ↦
    hRSST.ae_forall_bounds.mono fun _ hω ↦ one_le_rsstGenSize fun i _ ↦ (hω i).1
  have hZ_tend : ∀ᵐ ω₁ ∂P,
      Tendsto (fun k : ℕ ↦ Real.log (rsstGenSize (fun n ↦ dPlus n ω₁) k : ℝ) / Real.log k)
        atTop (𝓝 g) :=
    (ae_tendsto_log_rsstGenSize_div_log hRSST hγ).mono fun _ hω ↦ EReal.tendsto_coe.mp hω
  filter_upwards [ae_prod_fst hRSST.ae_forall_bounds, ae_prod_snd hrep.ae_forall_wRep_pos,
    ae_tendsto_log_sum_cutset_div_log hZ_pos hZ_tend hrep hA' hdrift] with ω hd hwpos hsum_tend
  refine isRecurrent_rsstConductance_of_cutset_tendsto (fun n ↦ (hd n).1)
    (fun k hk ℓ _ ↦ Real.toNNReal_pos.mpr (hwpos k hk ℓ)) hlt
    (hsum_tend.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_))
  have hsum : ∑ ℓ ∈ Finset.Icc 1 (rsstGenSize (fun n ↦ dPlus n ω.1) k),
      (Real.toNNReal (wRep k ℓ ω.2) : ℝ) =
      ∑ ℓ ∈ Finset.Icc 1 (rsstGenSize (fun n ↦ dPlus n ω.1) k), wRep k ℓ ω.2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ Real.coe_toNNReal _ (hwpos k hk ℓ).le
  dsimp only; rw [hsum]

/-- **Transience regime of Theorem 1 / Remark 2 for `RSSTw`**: if `(1 : EReal) < γ + α`, the
random walk on `RSSTw` is transient `(P.prod Q)`-almost surely. -/
theorem rsst_rwre_isTransient_of_one_lt_add
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {γ α : EReal} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    (hRSST : IsRSST P dPlus D) (hγ : HasRSSTLogGrowth P dPlus γ)
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) (hdrift : HasLogDrift Q r α)
    (hgt : (1 : EReal) < γ + α) :
    ∀ᵐ ω ∂(P.prod Q), (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω.1)
      (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsTransient (.root _) := by
  have hd_prod := ae_prod_fst (Q := Q) hRSST.ae_forall_bounds
  have hw_prod := ae_prod_snd (P := P) hrep.ae_forall_wRep_pos
  induction γ using EReal.rec with
  | bot => exact absurd rfl (ereal_ne_bot_of_nonneg (nonneg_of_hasRSSTLogGrowth hRSST hγ))
  | coe g =>
    obtain ⟨b, hgb, hbα⟩ := exists_real_lt_of_one_lt_coe_add hgt
    let ε : ℝ := (g + b - 1) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hZ_tend : ∀ᵐ ω₁ ∂P,
        Tendsto (fun k : ℕ ↦ Real.log (rsstGenSize (fun n ↦ dPlus n ω₁) k : ℝ) / Real.log k)
          atTop (𝓝 g) :=
      (ae_tendsto_log_rsstGenSize_div_log hRSST hγ).mono fun _ hω ↦ EReal.tendsto_coe.mp hω
    have hm_ev := eventually_mul_log_lt_of_tendsto_ereal hdrift.tendsto_meanLogWeight_div_log hbα
    filter_upwards [hd_prod, hw_prod, ae_prod_fst hZ_tend,
      ae_tendsto_maxCutsetLogDev_div_log_zero hZ_tend hrep hA'] with ω hd hwpos hZg hdev_ω
    let deg : ℕ → ℕ := fun n ↦ dPlus n ω.1
    let wLow : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal ((k : ℝ) ^ (b - ε))
    have hdeg1 : ∀ n, 1 ≤ deg n := fun n ↦ (hd n).1
    have hZ_low := eventually_rpow_le_of_tendsto_log
      (fun k _ ↦ by exact_mod_cast rsstGenSize_pos fun i _ ↦ hdeg1 i) hZg hε
    have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (g - ε) ≤ (rsstGenSize deg k : ℝ) ∧
        ∀ ℓ ∈ Finset.Icc 1 (rsstGenSize deg k), wLow k ≤ Real.toNNReal (wRep k ℓ ω.2) := by
      filter_upwards [eventually_ge_atTop 2, hZ_low, hdev_ω.eventually (gt_mem_nhds hε), hm_ev]
        with k hk hZk hdk hmk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
      refine ⟨hZk, fun ℓ hℓ ↦ Real.toNNReal_le_toNNReal ?_⟩
      have habs := abs_log_sub_le_maxCutsetLogDev (Q := Q) (r := r) (wRep := wRep) (k := k) hℓ ω.2
      have hdk' : maxCutsetLogDev Q r wRep k (rsstGenSize deg k) ω.2 < ε * Real.log k :=
        (div_lt_iff₀ hlog_pos).mp hdk
      rw [Real.rpow_def_of_pos hk_pos, mul_comm]
      exact (Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).1])).trans_eq
        (Real.exp_log (hwpos k (by omega) ℓ))
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
    have hsumm : Summable
        (fun k : ℕ ↦ 1 / ((rsstGenSize deg (k + 1) : ℝ) * (wLow (k + 1) : ℝ))) := by
      refine Summable.of_norm_bounded_eventually_nat ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + ε)))
        (eventually_atTop.mpr ⟨n₀, fun k hk ↦ ?_⟩)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hw1 : (wLow (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ (b - ε) :=
        Real.coe_toNNReal _ (Real.rpow_nonneg hk1_pos.le _)
      have hprod : ((k + 1 : ℕ) : ℝ) ^ (1 + ε) ≤
          (rsstGenSize deg (k + 1) : ℝ) * (wLow (k + 1) : ℝ) := by
        rw [hw1, show (1 + ε : ℝ) = (g - ε) + (b - ε) by dsimp only [ε]; ring,
          Real.rpow_add hk1_pos]
        exact mul_le_mul_of_nonneg_right (hn₀ (k + 1) (by omega)).1 (Real.rpow_nonneg hk1_pos.le _)
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hk1_pos _) hprod
    exact isTransient_rsstConductance_of_summable_lower_bound hdeg1
      (fun k hk ℓ _ ↦ Real.toNNReal_pos.mpr (hwpos k hk ℓ))
      (fun k hk ↦ Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _))
      (fun k hk ↦ (hn₀ k hk.le).2) hsumm
  | top =>
    have hZ_meas : ∀ k, Measurable (fun ω₁ : Ω_d ↦ rsstGenSize (fun n ↦ dPlus n ω₁) k) := fun k ↦ by
      simp_rw [rsstGenSize_def]; exact Finset.measurable_prod _ fun n _ ↦ hRSST.measurable n
    have hZ_pos : ∀ k, ∀ᵐ ω₁ ∂P, 1 ≤ rsstGenSize (fun n ↦ dPlus n ω₁) k := fun k ↦
      hRSST.ae_forall_bounds.mono fun _ hω ↦ one_le_rsstGenSize fun i _ ↦ (hω i).1
    have hZ_top : ∀ᵐ ω₁ ∂P,
        Tendsto (fun k : ℕ ↦ Real.log (rsstGenSize (fun n ↦ dPlus n ω₁) k : ℝ) / Real.log k)
          atTop atTop :=
      (ae_tendsto_log_rsstGenSize_div_log hRSST hγ).mono fun _ hω ↦
        EReal.tendsto_coe_nhds_top_iff.mp hω
    have hsq := ae_eventually_forall_cutset_sq_le_mul hZ_meas hZ_pos hZ_top hrep hA' hdrift
      (fun hbot ↦ ereal_not_top_and_bot_of_one_lt_add hgt ⟨rfl, hbot⟩)
    filter_upwards [hd_prod, hw_prod, hsq] with ω hd hwpos hsq_ω
    let deg : ℕ → ℕ := fun n ↦ dPlus n ω.1
    let wLow : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal ((k : ℝ) ^ (2 : ℝ) / (rsstGenSize deg k : ℝ))
    have hdeg1 : ∀ n, 1 ≤ deg n := fun n ↦ (hd n).1
    have hZpos : ∀ m, (0 : ℝ) < (rsstGenSize deg m : ℝ) :=
      fun m ↦ by exact_mod_cast rsstGenSize_pos fun i _ ↦ hdeg1 i
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_ge_atTop 1 |>.and hsq_ω)
    have hsumm : Summable
        (fun k : ℕ ↦ 1 / ((rsstGenSize deg (k + 1) : ℝ) * (wLow (k + 1) : ℝ))) := by
      refine ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr one_lt_two)).congr
        fun k ↦ ?_
      rw [Real.coe_toNNReal _ (div_nonneg (Real.rpow_nonneg (by positivity) _) (hZpos (k + 1)).le),
        mul_div_cancel₀ _ (hZpos (k + 1)).ne']
    exact isTransient_rsstConductance_of_summable_lower_bound hdeg1
      (fun k hk ℓ _ ↦ Real.toNNReal_pos.mpr (hwpos k hk ℓ))
      (fun k hk ↦ Real.toNNReal_pos.mpr
        (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) (hZpos k)))
      (fun k hk ℓ hℓ ↦ Real.toNNReal_le_toNNReal
        ((div_le_iff₀' (hZpos k)).mpr ((hn₀ k hk.le).2 ℓ hℓ))) hsumm

/-- **Remark 2 unified type dichotomy for `RSSTw`** (away from `γ = ⊤, α = ⊥`). -/
theorem rsst_rwre_type_dichotomy
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {γ α : EReal} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    (hRSST : IsRSST P dPlus D) (hγ : HasRSSTLogGrowth P dPlus γ)
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) (hdrift : HasLogDrift Q r α)
    (hne : ¬ (γ = ⊤ ∧ α = ⊥)) :
    (γ + α < 1 → ∀ᵐ ω ∂(P.prod Q), (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω.1)
      (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsRecurrent (.root _)) ∧
    ((1 : EReal) < γ + α → ∀ᵐ ω ∂(P.prod Q), (infConductanceKernel (rsstConductance
      (fun n ↦ dPlus n ω.1) (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsTransient (.root _)) :=
  ⟨rsst_rwre_isRecurrent_of_add_lt_one hRSST hγ hrep hA' hdrift hne,
    rsst_rwre_isTransient_of_one_lt_add hRSST hγ hrep hA' hdrift⟩

/-- **Theorem 1 (`\label{theorem1}`)**: for an `RSSTw` under Condition A$'$ with `0 < α`,
the random walk started at the root is recurrent a.s. if `γ + α < 1` and transient a.s. if
`γ + α > 1`. -/
theorem theorem1_rsst_rwre
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {γ α : EReal} {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    (hRSST : IsRSST P dPlus D) (hγ : HasRSSTLogGrowth P dPlus γ)
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) (hdrift : HasLogDrift Q r α)
    (hα_pos : 0 < α) :
    (γ + α < 1 → ∀ᵐ ω ∂(P.prod Q), (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω.1)
      (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsRecurrent (.root _)) ∧
    ((1 : EReal) < γ + α → ∀ᵐ ω ∂(P.prod Q), (infConductanceKernel (rsstConductance
      (fun n ↦ dPlus n ω.1) (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsTransient (.root _)) :=
  rsst_rwre_type_dichotomy hRSST hγ hrep hA' hdrift
    (ereal_add_wellDefined_of_nonneg_left (nonneg_of_hasRSSTLogGrowth hRSST hγ)
      (fun hbot ↦ absurd (hbot ▸ hα_pos) (by simp))).1

private lemma iIndepFun_dirac {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (x₀ : Ω) (f : ι → Ω → α) (hf : ∀ i, Measurable (f i)) :
    iIndepFun f (Measure.dirac x₀) := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmeas : ∀ i ∈ S, MeasurableSet (f i ⁻¹' sets i) := fun i hi ↦ hf i (hsets i hi)
  rw [Measure.dirac_apply' x₀ (Finset.measurableSet_biInter S hmeas),
    Finset.prod_congr rfl fun i hi ↦ Measure.dirac_apply' x₀ (hmeas i hi)]
  by_cases hx : x₀ ∈ ⋂ i ∈ S, f i ⁻¹' sets i
  · simp only [Set.indicator_of_mem hx, Pi.one_apply]
    exact (Finset.prod_eq_one fun i hi ↦ by
      simp [Set.indicator_of_mem (Set.mem_iInter₂.mp hx i hi)]).symm
  · simp only [Set.indicator_of_notMem hx]
    simp only [Set.mem_iInter, not_forall] at hx
    obtain ⟨i₀, hi₀, hnot⟩ := hx
    exact (Finset.prod_eq_zero hi₀ (by simp [Set.indicator_of_notMem hnot])).symm

/-- **Indeterminate `⊤ + ⊥` sharpness check**: in `EReal`, `⊤ + ⊥` evaluates to `⊥ < 1`,
yet `dPlus ≡ 2` (`γ = ⊤`) with `r_n ≡ exp(-1/2)` (`α = ⊥`) is transient (`¬ IsRecurrent`). -/
theorem not_isRecurrent_rsst_top_add_bot :
    let P : Measure Unit := Measure.dirac ()
    let Q : Measure Unit := Measure.dirac ()
    let dPlus : ℕ → Unit → ℕ := fun _ _ ↦ 2
    let r : ℕ → Unit → ℝ := fun _ _ ↦ Real.exp (-1 / 2)
    let wRep : ℕ → ℕ → Unit → ℝ := fun k _ ↦ envWeight r k
    IsRSST P dPlus 2 ∧ HasRSSTLogGrowth P dPlus ⊤ ∧
      IsCutsetReplicaEnv Q r wRep ∧ HasCondAPrime Q r ∧ HasLogDrift Q r ⊥ ∧
      (⊤ : EReal) + ⊥ < 1 ∧
      ∀ᵐ ω ∂(P.prod Q), ¬ (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω.1)
        (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsRecurrent (.root _) := by
  intro P Q dPlus r wRep
  have hRSST : IsRSST P dPlus 2 := isRSST_iff.mpr ⟨by norm_num, fun _ ↦ measurable_const,
    iIndepFun_dirac () dPlus fun _ ↦ measurable_const, fun _ ↦ .of_forall fun _ ↦ by norm_num⟩
  have hγ : HasRSSTLogGrowth P dPlus ⊤ := by
    rw [hasRSSTLogGrowth_iff, EReal.tendsto_coe_nhds_top_iff]
    simpa [P, dPlus] using tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)
  have henv : IsRandomWeightEnv Q r := isRandomWeightEnv_iff.mpr ⟨fun _ _ ↦ measurable_const,
    iIndepFun_dirac () (fun i : {k : ℕ // 1 ≤ k} ↦ r i) fun _ ↦ measurable_const,
    fun _ _ ↦ .of_forall fun _ ↦ Real.exp_pos _⟩
  have hintZero : ∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q := fun n _ ↦ by simp [Q, r]
  have hA' : HasCondAPrime Q r := hasCondAPrime_of_ae_abs_logIncrement_le henv hintZero
    (fun _ _ ↦ le_rfl) (fun n _ ↦ .of_forall fun ω ↦ by simp [logIncrement_apply, Q]) (by simp)
  have hdrift : HasLogDrift Q r ⊥ := by
    rw [hasLogDrift_iff]
    refine ⟨hintZero, EReal.tendsto_coe_nhds_bot_iff.mpr ?_⟩
    simpa [Q, r, mul_comm] using
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)
  refine ⟨hRSST, hγ, isCutsetReplicaEnv_const henv, hA', hdrift,
    by simpa using EReal.bot_lt_coe 1, .of_forall fun ω ↦ ?_⟩
  let w₀ : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (Real.exp (-1 / 2) ^ k)
  have hcongr : (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)) = fun k _ ↦ w₀ k := by
    ext k ℓ; simp [wRep, w₀, envWeight_apply, r]
  rw [hcongr, ← Kernel.isTransient_iff,
    rsstConductance_const_isTransient_iff (fun _ ↦ by norm_num)
      (fun k _ ↦ Real.toNNReal_pos.mpr (pow_pos (Real.exp_pos _) k))]
  have hlt : Real.exp (1 / 2) / 2 < 1 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 : (1 : ℝ) - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) :=
        Real.one_sub_inv_le_log_of_pos (by norm_num)
      have h2 : (1 : ℝ) - (4 / 3 : ℝ)⁻¹ ≤ Real.log (4 / 3) :=
        Real.one_sub_inv_le_log_of_pos (by norm_num)
      have h2eq : (2 : ℝ) = (3 / 2 : ℝ) * (4 / 3 : ℝ) := by norm_num
      rw [h2eq, Real.log_mul (by norm_num) (by norm_num)]; linarith
    have hexp : Real.exp (1 / 2) < 2 := by
      conv_rhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_exp.mpr hlog2
    linarith
  refine ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) hlt)).congr
    fun k ↦ ?_
  rw [Real.coe_toNNReal _ (pow_nonneg (Real.exp_pos _).le _)]
  simp only [rsstGenSize_apply, dPlus, Finset.prod_const, Finset.card_range, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [show (-1 / 2 : ℝ) = -(2⁻¹ : ℝ) by ring, Real.exp_neg, inv_pow, div_pow, one_div]
  have hne : (Real.exp 2⁻¹ ^ (k + 1)) ≠ 0 := (pow_pos (Real.exp_pos _) _).ne'
  field_simp [hne]

end RSSTTypeDichotomy

/-! ### 3. Theorem 2 (`\label{theorem2}`): Type dichotomy for `BPVETw` -/

section BPVETTypeDichotomy

variable {Ω_w : Type*} [MeasurableSpace Ω_w]

private lemma nonneg_of_hasBPVETLogGrowth {μ : ℕ → Measure ℕ}
    [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} {γ_v : EReal}
    (hD : HasBoundedOffspringSupport μ D) (hγ : HasBPVETLogGrowth μ γ_v) : 0 ≤ γ_v :=
  ge_of_tendsto (hasBPVETLogGrowth_iff.mp hγ) (.of_forall fun n ↦
    EReal.coe_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n)
      (Real.log_nonneg (one_le_bpvetOffspringMean hD n))))

private lemma bpvetMeanSize_add (μ : ℕ → Measure ℕ) (m n : ℕ) :
    bpvetMeanSize μ (m + n) = bpvetMeanSize μ m * bpvetMeanSize (fun j ↦ μ (m + j)) n := by
  simp only [bpvetMeanSize_apply, bpvetOffspringMean_apply]
  exact Finset.prod_range_add (fun k ↦ ∫ y : ℕ, (y : ℝ) ∂(μ k)) m n

private lemma infinite_ulamHarrisAliveSet {ω : List ℕ → ℕ} (hω : ∀ u, 1 ≤ ω u) :
    Infinite (ulamHarrisAliveSet ω) := by
  have halive : ∀ k : ℕ, List.replicate k 0 ∈ ulamHarrisAliveSet ω := fun k ↦ by
    induction k with
    | zero => exact nil_mem_ulamHarrisAliveSet ω
    | succ k ih => rw [List.replicate_succ', mem_ulamHarrisAliveSet_snoc_iff]; exact ⟨ih, hω _⟩
  exact Infinite.of_injective (fun k : ℕ ↦ ⟨List.replicate k 0, halive k⟩) fun _ _ hij ↦ by
    simpa using congrArg (fun x : ulamHarrisAliveSet ω ↦ x.1.length) hij

private lemma isRecurrent_bpvetConductance_of_cutset_tendsto
    {ω₁ : List ℕ → ℕ} {D : ℕ} (hω₁ : ∀ u, 1 ≤ ω₁ u ∧ ω₁ u ≤ D) {w : ℕ → ℕ → ℝ≥0}
    (hw_pos : ∀ k ≥ 1, ∀ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω₁ k), 0 < w k ℓ)
    {L : EReal} (hL : L < 1)
    (hlim : Tendsto (fun k : ℕ ↦ ((Real.log (∑ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω₁ k),
      (w k ℓ : ℝ)) / Real.log k : ℝ) : EReal)) atTop (𝓝 L)) :
    (infConductanceKernel (bpvetConductance ω₁ w)).IsRecurrent (aliveRoot ω₁) := by
  have : Infinite (ulamHarrisAliveSet ω₁) := infinite_ulamHarrisAliveSet fun u ↦ (hω₁ u).1
  have hC_pos : ∀ k ≥ 1, 0 < ∑ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω₁ k), (w k ℓ : ℝ) :=
    fun k hk ↦ Finset.sum_pos (fun ℓ hℓ ↦ NNReal.coe_pos.mpr (hw_pos k hk ℓ hℓ))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_ulamHarrisGenSize (D := D) fun v _ ↦ hω₁ v⟩⟩
  have hns : ¬ Summable (fun k : ℕ ↦
      (levelCutConductance (isTree_aliveTreeGraph ω₁) (aliveRoot ω₁)
        (bpvetConductance ω₁ w) k)⁻¹) := by
    simpa only [levelCutConductance_bpvet ω₁ w] using
      not_summable_inv_of_tendsto_log_div_lt_one hC_pos hL hlim
  exact isRecurrent_of_not_summable_inv_levelCutConductance
    (isTree_aliveTreeGraph ω₁) (aliveRoot ω₁) (isLocallyFiniteConductance_bpvet ω₁ w)
    (connected_conductanceSupportGraph_bpvet ω₁ hw_pos) (fun _ _ h ↦ bpvetConductance_supp_le h) hns

private lemma isRecurrent_bpvetConductance_const_of_tendsto
    {ω₁ : List ℕ → ℕ} {D : ℕ} (hω₁ : ∀ u, 1 ≤ ω₁ u ∧ ω₁ u ≤ D) {w₀ : ℕ → ℝ≥0}
    (hw₀ : ∀ k ≥ 1, 0 < w₀ k) {L : EReal} (hL : L < 1)
    (hlim : Tendsto (fun k : ℕ ↦ ((Real.log ((ulamHarrisGenSize ω₁ k : ℝ) * (w₀ k : ℝ)) /
      Real.log k : ℝ) : EReal)) atTop (𝓝 L)) :
    (infConductanceKernel (bpvetConductance ω₁ (fun k _ ↦ w₀ k))).IsRecurrent (aliveRoot ω₁) := by
  refine isRecurrent_bpvetConductance_of_cutset_tendsto hω₁ (fun k hk _ _ ↦ hw₀ k hk) hL
    (hlim.congr fun k ↦ ?_)
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

private lemma bpvetConductance_ae_prod_isTransient_of_lower
    {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ}
    (hD : HasBoundedOffspringSupport μ D) {Q : Measure Ω_w} (w : Ω_w → ℕ → ℕ → ℝ≥0)
    (hw_pos : ∀ᵐ ω₂ ∂Q, ∀ k ≥ 1, ∀ ℓ, 0 < w ω₂ k ℓ)
    {wLow : ℕ → ℝ≥0} (hwLow_pos : ∀ k ≥ 1, 0 < wLow k)
    (hwLow_sum : Summable (fun k : ℕ ↦ 1 / (bpvetMeanSize μ (k + 1) * (wLow (k + 1) : ℝ))))
    (hae_cut : ∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q),
      ∀ᶠ k : ℕ in atTop, ∀ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω.1 k), wLow k ≤ w ω.2 k ℓ) :
    ∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q),
      (infConductanceKernel (bpvetConductance ω.1 (w ω.2))).IsTransient (aliveRoot ω.1) := by
  have hshift_tr : ∀ n₀ : ℕ, ∀ᵐ ω₁ ∂(bpvetTreeMeasure μ),
      (infConductanceKernel (bpvetLevelConductance (ulamHarrisShift (List.replicate n₀ 0) ω₁)
        (fun k ↦ wLow (n₀ + k)))).IsTransient
        (aliveRoot (ulamHarrisShift (List.replicate n₀ 0) ω₁)) := fun n₀ ↦ by
    let μ_s : ℕ → Measure ℕ := fun j ↦ μ (n₀ + j)
    let c_s : ℕ → ℝ≥0 := fun k ↦ wLow (n₀ + k)
    have hD_s : HasBoundedOffspringSupport μ_s D := hasBoundedOffspringSupport_iff.mpr
      ⟨(hasBoundedOffspringSupport_iff.mp hD).1,
        fun j ↦ (hasBoundedOffspringSupport_iff.mp hD).2 (n₀ + j)⟩
    have hc_s : ∀ k ≥ 1, 0 < c_s k := fun k hk ↦ hwLow_pos (n₀ + k) (by omega)
    have hsum_s : Summable (fun k : ℕ ↦ 1 / (bpvetMeanSize μ_s (k + 1) * (c_s (k + 1) : ℝ))) := by
      have hcongr : (fun k : ℕ ↦ 1 / (bpvetMeanSize μ_s (k + 1) * (c_s (k + 1) : ℝ))) =
          fun k : ℕ ↦ bpvetMeanSize μ n₀ *
            (1 / (bpvetMeanSize μ (k + n₀ + 1) * (wLow (k + n₀ + 1) : ℝ))) := by
        ext k
        have hM_ne : bpvetMeanSize μ n₀ ≠ 0 := (bpvetMeanSize_pos hD n₀).ne'
        have hM_eq := bpvetMeanSize_add μ n₀ (k + 1)
        dsimp only [μ_s, c_s]
        rw [show n₀ + (k + 1) = k + n₀ + 1 by omega] at hM_eq ⊢
        rw [hM_eq]; field_simp [hM_ne]
      rw [hcongr]
      exact ((summable_nat_add_iff n₀).mpr hwLow_sum).mul_left (bpvetMeanSize μ n₀)
    have hmp : MeasurePreserving (ulamHarrisShift (List.replicate n₀ 0))
        (bpvetTreeMeasure μ) (bpvetTreeMeasure μ_s) :=
      ⟨measurable_ulamHarrisShift (List.replicate n₀ 0),
        (bpvetTreeMeasure_map_ulamHarrisShift μ (List.replicate n₀ 0)).trans
          (by simp only [List.length_replicate]; rfl)⟩
    exact hmp.quasiMeasurePreserving.ae (ae_isTransient_bpvetLevelConductance hD_s hc_s hsum_s)
  filter_upwards [ae_prod_fst (Q := Q) (ae_forall_one_le_and_le_bpvetTreeMeasure hD),
    ae_prod_snd (P := bpvetTreeMeasure μ) hw_pos,
    ae_prod_fst (Q := Q) (ae_all_iff.mpr hshift_tr), hae_cut] with ω hω₁ hwpos htr_all hev_cut
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev_cut
  exact isTransient_bpvetConductance_of_shifted_transient (fun u ↦ (hω₁ u).1)
    (fun k hk ℓ _ ↦ hwpos k hk ℓ) (fun k hk ↦ hwLow_pos k (by omega))
    (fun k hk ℓ hℓ ↦ hn₀ k (by omega) ℓ hℓ) (htr_all n₀)

/-- **Recurrence regime of Theorem 2 for `BPVETw`**: if `γ_v + α < 1` (with
`¬ (γ_v = ⊤ ∧ α = ⊥)`), the random walk on `BPVETw` is recurrent almost surely. -/
theorem bpvet_rwre_isRecurrent_of_add_lt_one
    {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} {γ_v α : EReal}
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    (hD : HasBoundedOffspringSupport μ D) (hγ : HasBPVETLogGrowth μ γ_v)
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) (hdrift : HasLogDrift Q r α)
    (hne : ¬ (γ_v = ⊤ ∧ α = ⊥)) (hlt : γ_v + α < 1) :
    ∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q), (infConductanceKernel (bpvetConductance ω.1
      (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsRecurrent (aliveRoot ω.1) := by
  obtain ⟨g, rfl, _⟩ :=
    ereal_eq_coe_of_nonneg_of_add_lt_one (nonneg_of_hasBPVETLogGrowth hD hγ) hne hlt
  have hZ_pos : ∀ k, ∀ᵐ ω₁ ∂(bpvetTreeMeasure μ), 1 ≤ ulamHarrisGenSize ω₁ k := fun k ↦
    (ae_forall_one_le_and_le_bpvetTreeMeasure hD).mono fun _ hω ↦
      one_le_ulamHarrisGenSize fun v _ ↦ hω v
  have hZ_tend : ∀ᵐ ω₁ ∂(bpvetTreeMeasure μ),
      Tendsto (fun k : ℕ ↦ Real.log (ulamHarrisGenSize ω₁ k : ℝ) / Real.log k) atTop (𝓝 g) :=
    (ae_tendsto_log_ulamHarrisGenSize_div_log hD hγ).mono fun _ hω ↦ EReal.tendsto_coe.mp hω
  filter_upwards [ae_prod_fst (ae_forall_one_le_and_le_bpvetTreeMeasure hD),
    ae_prod_snd hrep.ae_forall_wRep_pos,
    ae_tendsto_log_sum_cutset_div_log hZ_pos hZ_tend hrep hA' hdrift] with ω hω₁ hwpos hsum_tend
  refine isRecurrent_bpvetConductance_of_cutset_tendsto hω₁
    (fun k hk ℓ _ ↦ Real.toNNReal_pos.mpr (hwpos k hk ℓ)) hlt
    (hsum_tend.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_))
  have hsum : ∑ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω.1 k), (Real.toNNReal (wRep k ℓ ω.2) : ℝ) =
      ∑ ℓ ∈ Finset.Icc 1 (ulamHarrisGenSize ω.1 k), wRep k ℓ ω.2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ Real.coe_toNNReal _ (hwpos k hk ℓ).le
  dsimp only; rw [hsum]

/-- **Transience regime of Theorem 2 for `BPVETw`**: if `(1 : EReal) < γ_v + α`, the random
walk on `BPVETw` is transient `((bpvetTreeMeasure μ).prod Q)`-almost surely. -/
theorem bpvet_rwre_isTransient_of_one_lt_add
    {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} {γ_v α : EReal}
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    (hD : HasBoundedOffspringSupport μ D) (hγ : HasBPVETLogGrowth μ γ_v)
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) (hdrift : HasLogDrift Q r α)
    (hgt : (1 : EReal) < γ_v + α) :
    ∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q), (infConductanceKernel (bpvetConductance ω.1
      (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsTransient (aliveRoot ω.1) := by
  have hZ_int : ∀ k, Integrable (fun ω₁ ↦ (ulamHarrisGenSize ω₁ k : ℝ)) (bpvetTreeMeasure μ) :=
    fun k ↦ Integrable.of_mem_Icc 0 ((D : ℝ) ^ k)
      (measurable_from_top.comp (measurable_ulamHarrisGenSize k)).aemeasurable
      ((ae_forall_one_le_and_le_bpvetTreeMeasure hD).mono fun _ hω ↦ ⟨Nat.cast_nonneg _, by
        exact_mod_cast ulamHarrisGenSize_le_pow (D := D) (n := k) fun v _ ↦ (hω v).2⟩)
  obtain ⟨wLow, hwLow_pos, hwLow_sum, hae_cut⟩ :=
    exists_summable_inv_mul_and_ae_eventually_cutset_ge measurable_ulamHarrisGenSize
      (one_le_bpvetMeanSize hD) hZ_int (integral_ulamHarrisGenSize_bpvetTreeMeasure hD)
      (tendsto_log_bpvetMeanSize_div_log hD hγ) hrep hA' hdrift hgt
      (ereal_not_top_and_bot_of_one_lt_add hgt)
  refine bpvetConductance_ae_prod_isTransient_of_lower hD
    (fun ω₂ k ℓ ↦ Real.toNNReal (wRep k ℓ ω₂))
    (hrep.ae_forall_wRep_pos.mono fun _ h k hk ℓ ↦ Real.toNNReal_pos.mpr (h k hk ℓ))
    (wLow := fun k ↦ Real.toNNReal (wLow k))
    (fun k hk ↦ Real.toNNReal_pos.mpr (hwLow_pos k hk))
    (hwLow_sum.congr fun k ↦ by rw [Real.coe_toNNReal _ (hwLow_pos (k + 1) (by omega)).le]) ?_
  filter_upwards [hae_cut] with ω hω
  exact hω.mono fun k hk ℓ hℓ ↦ Real.toNNReal_le_toNNReal (hk ℓ hℓ)

/-- **Theorem 2 (`\label{theorem2}`)**: for a `BPVETw` under Condition A$'$ (away from
`γ_v = ⊤, α = ⊥`), the walk started at the root is recurrent a.s. if `γ_v + α < 1` and
transient a.s. if `γ_v + α > 1`. -/
theorem theorem2_bpvet_rwre
    {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} {γ_v α : EReal}
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ} {wRep : ℕ → ℕ → Ω_w → ℝ}
    (hD : HasBoundedOffspringSupport μ D) (hγ : HasBPVETLogGrowth μ γ_v)
    (hrep : IsCutsetReplicaEnv Q r wRep) (hA' : HasCondAPrime Q r) (hdrift : HasLogDrift Q r α)
    (hne : ¬ (γ_v = ⊤ ∧ α = ⊥)) :
    (γ_v + α < 1 → ∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q), (infConductanceKernel
      (bpvetConductance ω.1 (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsRecurrent
        (aliveRoot ω.1)) ∧
    ((1 : EReal) < γ_v + α → ∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q), (infConductanceKernel
      (bpvetConductance ω.1 (fun k ℓ ↦ Real.toNNReal (wRep k ℓ ω.2)))).IsTransient
        (aliveRoot ω.1)) :=
  ⟨bpvet_rwre_isRecurrent_of_add_lt_one hD hγ hrep hA' hdrift hne,
    bpvet_rwre_isTransient_of_one_lt_add hD hγ hrep hA' hdrift⟩

end BPVETTypeDichotomy

/-! ### 4. Remarks 3 & 6 (`\label{remSSRT}`): Level-constant weights under Condition A alone -/

section LevelConstantConditionA

variable {Ω_d Ω_w : Type*} [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]

/-- **Remark 6 (`\label{remSSRT}`)**: when cutset edge weights are constant within each level
(`w_{k,ℓ} = w₀ k`), `RSST` is recurrent if `lim log(Z_n w₀ n) / log n < 1` and transient if
`lim log(Z_n w₀ n) / log n > 1`. -/
theorem remark6_rsst_level_const_of_tendsto_log {deg : ℕ → ℕ} (hdeg : ∀ n, 1 ≤ deg n)
    {w₀ : ℕ → ℝ≥0} (hw₀ : ∀ k ≥ 1, 0 < w₀ k) {L : EReal}
    (hlim : Tendsto (fun n : ℕ ↦
      ((Real.log ((rsstGenSize deg n : ℝ) * (w₀ n : ℝ)) / Real.log n : ℝ) : EReal))
      atTop (𝓝 L)) :
    (L < 1 →
      (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k))).IsRecurrent (.root deg)) ∧
    ((1 : EReal) < L →
      (infConductanceKernel (rsstConductance deg (fun k _ ↦ w₀ k))).IsTransient (.root deg)) :=
  ⟨rsstConductance_const_isRecurrent_of_tendsto_log_lt_one hdeg hw₀ hlim,
    rsstConductance_const_isTransient_of_one_lt_tendsto_log hdeg hw₀ hlim⟩

/-- **Remarks 3 & 6 (`\label{remSSRT}`) for `RSST` under Condition A alone**: when all edges in
level `k` share `w_k(ω₂) = envWeight r k ω₂`, `HasCondA Q r` alone yields recurrence a.s. for
`γ + α < 1` and transience a.s. for `1 < γ + α`. -/
theorem remark3_6_rsst_level_const_rwre
    {P : Measure Ω_d} [IsProbabilityMeasure P] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {γ α : EReal} {r : ℕ → Ω_w → ℝ}
    (hRSST : IsRSST P dPlus D) (hγ : HasRSSTLogGrowth P dPlus γ)
    (henv : IsRandomWeightEnv Q r) (hA : HasCondA Q r) (hdrift : HasLogDrift Q r α)
    (hne : ¬ (γ = ⊤ ∧ α = ⊥)) :
    (γ + α < 1 → ∀ᵐ ω ∂(P.prod Q), (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω.1)
      (fun k _ ↦ Real.toNNReal (envWeight r k ω.2)))).IsRecurrent (.root _)) ∧
    ((1 : EReal) < γ + α → ∀ᵐ ω ∂(P.prod Q), (infConductanceKernel (rsstConductance
      (fun n ↦ dPlus n ω.1) (fun k _ ↦ Real.toNNReal (envWeight r k ω.2)))).IsTransient
        (.root _)) := by
  have hlim_prod : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q),
      (∀ n, 1 ≤ dPlus n ω.1) ∧ (∀ k ≥ 1, 0 < Real.toNNReal (envWeight r k ω.2)) ∧
      Tendsto (fun n : ℕ ↦ ((Real.log ((rsstGenSize (fun k ↦ dPlus k ω.1) n : ℝ) *
        (Real.toNNReal (envWeight r n ω.2) : ℝ)) / Real.log n : ℝ) : EReal))
        atTop (𝓝 (γ + α)) := by
    filter_upwards [ae_prod_fst hRSST.ae_forall_bounds, ae_prod_snd (ae_forall_pos_of_env henv),
      ae_prod_fst (ae_tendsto_log_rsstGenSize_div_log hRSST hγ),
      ae_prod_snd (ae_tendsto_log_envWeight_div_log henv hA hdrift)] with ω hd hr hZ hw
    have hdeg1 : ∀ n, 1 ≤ dPlus n ω.1 := fun n ↦ (hd n).1
    have hw_pos : ∀ k ≥ 1, 0 < envWeight r k ω.2 :=
      fun k _ ↦ envWeight_pos fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1
    refine ⟨hdeg1, fun k hk ↦ Real.toNNReal_pos.mpr (hw_pos k hk), ?_⟩
    have hmul := tendsto_log_mul_div_log_ereal
      (fun k _ ↦ by exact_mod_cast rsstGenSize_pos fun i _ ↦ hdeg1 i) hw_pos hZ hw hne
      (ereal_not_bot_and_top_of_nonneg (nonneg_of_hasRSSTLogGrowth hRSST hγ) α)
    exact hmul.congr fun n ↦ by
      rw [Real.coe_toNNReal _ (envWeight_pos fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1).le]
  exact ⟨fun hlt ↦ hlim_prod.mono fun _ ⟨h1, h2, h3⟩ ↦
      (remark6_rsst_level_const_of_tendsto_log h1 h2 h3).1 hlt,
    fun hgt ↦ hlim_prod.mono fun _ ⟨h1, h2, h3⟩ ↦
      (remark6_rsst_level_const_of_tendsto_log h1 h2 h3).2 hgt⟩

/-- **Remark 3 for `BPVET` under Condition A alone**: when all cutset edges in level `k`
share `w_k(ω₂) = envWeight r k ω₂`, `HasCondA Q r` alone yields recurrence for `γ_v + α < 1`
and transience for `1 < γ_v + α`. -/
theorem remark3_bpvet_level_const_rwre
    {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} {γ_v α : EReal}
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ}
    (hD : HasBoundedOffspringSupport μ D) (hγ : HasBPVETLogGrowth μ γ_v)
    (henv : IsRandomWeightEnv Q r) (hA : HasCondA Q r) (hdrift : HasLogDrift Q r α)
    (hne : ¬ (γ_v = ⊤ ∧ α = ⊥)) :
    (γ_v + α < 1 → ∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q), (infConductanceKernel
      (bpvetConductance ω.1 (fun k _ ↦ Real.toNNReal (envWeight r k ω.2)))).IsRecurrent
        (aliveRoot ω.1)) ∧
    ((1 : EReal) < γ_v + α → ∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q), (infConductanceKernel
      (bpvetConductance ω.1 (fun k _ ↦ Real.toNNReal (envWeight r k ω.2)))).IsTransient
        (aliveRoot ω.1)) := by
  have hγ_nn := nonneg_of_hasBPVETLogGrowth hD hγ
  have hw_ae := ae_tendsto_log_envWeight_div_log henv hA hdrift
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨g, rfl, _⟩ := ereal_eq_coe_of_nonneg_of_add_lt_one hγ_nn hne hlt
    have hZ_prod := ae_prod_fst (Q := Q) (ae_tendsto_log_ulamHarrisGenSize_div_log hD hγ)
    filter_upwards [ae_prod_fst (Q := Q) (ae_forall_one_le_and_le_bpvetTreeMeasure hD),
      ae_prod_snd (P := bpvetTreeMeasure μ) (ae_forall_pos_of_env henv), hZ_prod,
      ae_prod_snd (P := bpvetTreeMeasure μ) hw_ae] with ω hω₁ hr hZ hw
    have hw_pos : ∀ k ≥ 1, 0 < envWeight r k ω.2 :=
      fun k _ ↦ envWeight_pos fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1
    refine isRecurrent_bpvetConductance_const_of_tendsto hω₁
      (fun k hk ↦ Real.toNNReal_pos.mpr (hw_pos k hk)) hlt ?_
    have hmul := tendsto_log_mul_div_log_ereal
      (fun k _ ↦ by exact_mod_cast one_le_ulamHarrisGenSize fun v _ ↦ hω₁ v) hw_pos hZ hw hne
      (ereal_not_bot_and_top_of_nonneg hγ_nn α)
    exact hmul.congr fun k ↦ by
      rw [Real.coe_toNNReal _ (envWeight_pos fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1).le]
  · obtain ⟨b, hbα, h1gb⟩ : ∃ b : ℝ, (b : EReal) < α ∧ (1 : EReal) < γ_v + (b : EReal) := by
      induction γ_v using EReal.rec with
      | bot => exact absurd rfl (ereal_ne_bot_of_nonneg hγ_nn)
      | coe g =>
        obtain ⟨b, hgb, hbα⟩ := exists_real_lt_of_one_lt_coe_add hgt
        exact ⟨b, hbα, by rw [← EReal.coe_add, ← EReal.coe_one, EReal.coe_lt_coe_iff]; linarith⟩
      | top =>
        obtain ⟨b, hbα⟩ := exists_real_lt_of_ne_bot
          (fun hbot ↦ ereal_not_top_and_bot_of_one_lt_add hgt ⟨rfl, hbot⟩)
        exact ⟨b, hbα, by rw [EReal.top_add_coe]; exact EReal.coe_lt_top 1⟩
    let wLow : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal ((k : ℝ) ^ b)
    have hwLow_pos : ∀ k ≥ 1, 0 < wLow k := fun k hk ↦
      Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) b)
    have hwLow_sum : Summable (fun k : ℕ ↦ 1 / (bpvetMeanSize μ (k + 1) * (wLow (k + 1) : ℝ))) :=
      (summable_inv_mul_of_tendsto_log_div_gt_one (fun k _ ↦ bpvetMeanSize_pos hD k)
        (fun k hk ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) b)
        (tendsto_log_bpvetMeanSize_div_log hD hγ) (tendsto_log_rpow_ereal b)
        (ereal_not_bot_and_top_of_nonneg hγ_nn (b : EReal)) h1gb).congr fun k ↦ by
        rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by positivity) b)]
    have hae_Q : ∀ᵐ ω₂ ∂Q, ∀ᶠ k : ℕ in atTop, wLow k ≤ Real.toNNReal (envWeight r k ω₂) := by
      filter_upwards [ae_forall_pos_of_env henv, hw_ae] with ω₂ hr hw
      filter_upwards [eventually_ge_atTop 2,
        eventually_mul_log_lt_of_tendsto_ereal hw hbα] with k hk h1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hwk : 0 < envWeight r k ω₂ := envWeight_pos fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1
      refine Real.toNNReal_le_toNNReal ?_
      rw [Real.rpow_def_of_pos hk_pos, mul_comm]
      exact (Real.exp_le_exp.mpr h1.le).trans_eq (Real.exp_log hwk)
    exact bpvetConductance_ae_prod_isTransient_of_lower hD
      (fun ω₂ k _ ↦ Real.toNNReal (envWeight r k ω₂))
      ((ae_forall_pos_of_env henv).mono fun _ hr k _ ℓ ↦ Real.toNNReal_pos.mpr
        (envWeight_pos fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1))
      hwLow_pos hwLow_sum ((ae_prod_snd (P := bpvetTreeMeasure μ) hae_Q).mono fun _ h ↦
        h.mono fun _ hk _ _ ↦ hk)

end LevelConstantConditionA

/-! ### 5. Remark 4(1) & 4(2): Deterministic power weights `w_n = n^α` and half-line `ℤ^+` -/

section Remark4PowerAndHalfLine

/-- Deterministic power-law edge weight `w_0 = 1` and `w_n = n^α` for `n ≥ 1`. -/
noncomputable def powerEnvWeight (α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else (n : ℝ) ^ α

/-- Definitional unfolding of `powerEnvWeight`. -/
theorem powerEnvWeight_def (α : ℝ) (n : ℕ) :
    powerEnvWeight α n = if n = 0 then 1 else (n : ℝ) ^ α := by rfl

/-- Pointwise evaluation of `powerEnvWeight`. -/
@[simp, grind =]
theorem powerEnvWeight_apply (α : ℝ) (n : ℕ) :
    powerEnvWeight α n = if n = 0 then 1 else (n : ℝ) ^ α := by rfl

theorem powerEnvWeight_zero (α : ℝ) : powerEnvWeight α 0 = 1 := by simp

theorem powerEnvWeight_of_pos (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    powerEnvWeight α n = (n : ℝ) ^ α := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

theorem powerEnvWeight_pos (α : ℝ) (n : ℕ) : 0 < powerEnvWeight α n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [powerEnvWeight_of_pos α (Nat.pos_of_ne_zero hn)]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) α

theorem powerEnvWeight_zero_exponent (n : ℕ) : powerEnvWeight 0 n = 1 := by
  by_cases hn : n = 0 <;> simp [hn]

/-- Logarithmic exponent `log (powerEnvWeight α n) / log n → α` as `n → ∞`. -/
theorem tendsto_log_powerEnvWeight_div_log (α : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (powerEnvWeight α n) / Real.log n) atTop (𝓝 α) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  dsimp only
  rw [powerEnvWeight_of_pos α (by omega), Real.log_rpow hn_pos,
    mul_div_cancel_right₀ _ (Real.log_pos (by exact_mod_cast hn)).ne']

private lemma tendsto_log_toNNReal_powerEnvWeight (α : ℝ) :
    Tendsto (fun n : ℕ ↦
      ((Real.log ((Real.toNNReal (powerEnvWeight α n) : ℝ)) / Real.log n : ℝ) : EReal))
      atTop (𝓝 (α : EReal)) :=
  EReal.tendsto_coe.mpr ((tendsto_log_powerEnvWeight_div_log α).congr fun n ↦ by
    rw [Real.coe_toNNReal _ (powerEnvWeight_pos α n).le])

/-- **Remark 4(1) (`RSST` with deterministic power weights `w_n = n^α`)**: for `P`-a.e. `ω₁`,
the biased walk on `RSST` with weights `w_n = n^α` (`w_0 = 1`) is recurrent if `γ + α < 1`
and transient if `γ + α > 1`. -/
theorem remark4_part1_rsst_power_weights
    {Ω_d : Type*} [MeasurableSpace Ω_d] {P : Measure Ω_d} [IsProbabilityMeasure P]
    {dPlus : ℕ → Ω_d → ℕ} {D : ℕ} {γ : EReal} (α : ℝ)
    (hRSST : IsRSST P dPlus D) (hγ : HasRSSTLogGrowth P dPlus γ) :
    (γ + (α : EReal) < 1 → ∀ᵐ ω₁ ∂P, (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω₁)
      (fun k _ ↦ Real.toNNReal (powerEnvWeight α k)))).IsRecurrent (.root _)) ∧
    ((1 : EReal) < γ + (α : EReal) → ∀ᵐ ω₁ ∂P, (infConductanceKernel (rsstConductance
      (fun n ↦ dPlus n ω₁) (fun k _ ↦ Real.toNNReal (powerEnvWeight α k)))).IsTransient
        (.root _)) := by
  let w₀ : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (powerEnvWeight α k)
  have hw₀_pos : ∀ k ≥ 1, 0 < w₀ k := fun k _ ↦ Real.toNNReal_pos.mpr (powerEnvWeight_pos α k)
  have hlim_ae : ∀ᵐ ω₁ ∂P, (∀ n, 1 ≤ dPlus n ω₁) ∧
      Tendsto (fun n : ℕ ↦ ((Real.log ((rsstGenSize (fun k ↦ dPlus k ω₁) n : ℝ) *
        (w₀ n : ℝ)) / Real.log n : ℝ) : EReal)) atTop (𝓝 (γ + (α : EReal))) := by
    filter_upwards [hRSST.ae_forall_bounds, ae_tendsto_log_rsstGenSize_div_log hRSST hγ]
      with ω₁ hd hZ
    have hdeg1 : ∀ n, 1 ≤ dPlus n ω₁ := fun n ↦ (hd n).1
    exact ⟨hdeg1, tendsto_log_mul_div_log_ereal
      (fun k _ ↦ by exact_mod_cast rsstGenSize_pos fun i _ ↦ hdeg1 i)
      (fun k hk ↦ NNReal.coe_pos.mpr (hw₀_pos k hk)) hZ
      (tendsto_log_toNNReal_powerEnvWeight α) (by simp)
      (ereal_not_bot_and_top_of_nonneg (nonneg_of_hasRSSTLogGrowth hRSST hγ) (α : EReal))⟩
  exact ⟨fun hlt ↦ hlim_ae.mono fun _ ⟨h1, h2⟩ ↦
      (remark6_rsst_level_const_of_tendsto_log h1 hw₀_pos h2).1 hlt,
    fun hgt ↦ hlim_ae.mono fun _ ⟨h1, h2⟩ ↦
      (remark6_rsst_level_const_of_tendsto_log h1 hw₀_pos h2).2 hgt⟩

/-- **Remark 4(1) (`BPVET` with deterministic power weights `w_n = n^α`)**: for
`bpvetTreeMeasure μ`-a.e. `ω₁`, the biased walk on `BPVET` with weights `w_n = n^α` (`w_0 = 1`)
is recurrent if `γ_v + α < 1` and transient if `γ_v + α > 1`. -/
theorem remark4_part1_bpvet_power_weights
    {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D : ℕ} {γ_v : EReal} (α : ℝ)
    (hD : HasBoundedOffspringSupport μ D) (hγ : HasBPVETLogGrowth μ γ_v) :
    (γ_v + (α : EReal) < 1 → ∀ᵐ ω₁ ∂(bpvetTreeMeasure μ), (infConductanceKernel
      (bpvetConductance ω₁ (fun k _ ↦ Real.toNNReal (powerEnvWeight α k)))).IsRecurrent
        (aliveRoot ω₁)) ∧
    ((1 : EReal) < γ_v + (α : EReal) → ∀ᵐ ω₁ ∂(bpvetTreeMeasure μ), (infConductanceKernel
      (bpvetConductance ω₁ (fun k _ ↦ Real.toNNReal (powerEnvWeight α k)))).IsTransient
        (aliveRoot ω₁)) := by
  let w₀ : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (powerEnvWeight α k)
  have hw₀_pos : ∀ k ≥ 1, 0 < w₀ k := fun k _ ↦ Real.toNNReal_pos.mpr (powerEnvWeight_pos α k)
  have hγ_nn := nonneg_of_hasBPVETLogGrowth hD hγ
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · filter_upwards [ae_forall_one_le_and_le_bpvetTreeMeasure hD,
      ae_tendsto_log_ulamHarrisGenSize_div_log hD hγ] with ω₁ hω₁ hZ
    exact isRecurrent_bpvetConductance_const_of_tendsto hω₁ hw₀_pos hlt
      (tendsto_log_mul_div_log_ereal
        (fun k _ ↦ by exact_mod_cast one_le_ulamHarrisGenSize fun v _ ↦ hω₁ v)
        (fun k hk ↦ NNReal.coe_pos.mpr (hw₀_pos k hk)) hZ
        (tendsto_log_toNNReal_powerEnvWeight α) (by simp)
        (ereal_not_bot_and_top_of_nonneg hγ_nn (α : EReal)))
  · have hsum := summable_inv_mul_of_tendsto_log_div_gt_one (fun k _ ↦ bpvetMeanSize_pos hD k)
      (fun k hk ↦ NNReal.coe_pos.mpr (hw₀_pos k hk)) (tendsto_log_bpvetMeanSize_div_log hD hγ)
      (tendsto_log_toNNReal_powerEnvWeight α)
        (ereal_not_bot_and_top_of_nonneg hγ_nn (α : EReal)) hgt
    simpa only [bpvetLevelConductance_def] using
      ae_isTransient_bpvetLevelConductance hD hw₀_pos hsum

/-- **Remark 4(1) combined statement** for deterministic power weights `w_n = n^α` on both
`RSST` and `BPVET` (including `w_n ≡ 1` at `α = 0`). -/
theorem remark4_part1_power_weights
    {Ω_d : Type*} [MeasurableSpace Ω_d] {P : Measure Ω_d} [IsProbabilityMeasure P]
    {dPlus : ℕ → Ω_d → ℕ} {D_T : ℕ} {γ : EReal}
    {μ : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (μ n)] {D_B : ℕ} {γ_v : EReal} (α : ℝ)
    (hRSST : IsRSST P dPlus D_T) (hγ : HasRSSTLogGrowth P dPlus γ)
    (hD : HasBoundedOffspringSupport μ D_B) (hγ_v : HasBPVETLogGrowth μ γ_v) :
    ((γ + (α : EReal) < 1 → ∀ᵐ ω₁ ∂P, (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω₁)
      (fun k _ ↦ Real.toNNReal (powerEnvWeight α k)))).IsRecurrent (.root _)) ∧
    ((1 : EReal) < γ + (α : EReal) → ∀ᵐ ω₁ ∂P, (infConductanceKernel (rsstConductance
      (fun n ↦ dPlus n ω₁) (fun k _ ↦ Real.toNNReal (powerEnvWeight α k)))).IsTransient
        (.root _))) ∧
    ((γ_v + (α : EReal) < 1 → ∀ᵐ ω₁ ∂(bpvetTreeMeasure μ), (infConductanceKernel
      (bpvetConductance ω₁ (fun k _ ↦ Real.toNNReal (powerEnvWeight α k)))).IsRecurrent
        (aliveRoot ω₁)) ∧
    ((1 : EReal) < γ_v + (α : EReal) → ∀ᵐ ω₁ ∂(bpvetTreeMeasure μ), (infConductanceKernel
      (bpvetConductance ω₁ (fun k _ ↦ Real.toNNReal (powerEnvWeight α k)))).IsTransient
        (aliveRoot ω₁))) :=
  ⟨remark4_part1_rsst_power_weights α hRSST hγ, remark4_part1_bpvet_power_weights α hD hγ_v⟩

private lemma isRecurrent_halfLine_of_tendsto_log_lt_one {u : ℕ → ℝ≥0} {α : EReal}
    (hu : ∀ k, 0 < u k) (hlt : α < 1)
    (hw : Tendsto (fun n : ℕ ↦ ((Real.log (u n : ℝ) / Real.log n : ℝ) : EReal)) atTop (𝓝 α)) :
    (halfLineKernel u).IsRecurrent 0 := by
  have hc_supp : ∀ x y : ℕ, 0 < halfLineConductance u x y → natLineGraph.Adj x y := fun x y hxy ↦ by
    rw [natLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
    rw [halfLineConductance_apply] at hxy
    split_ifs at hxy with h1 h2
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact absurd hxy (lt_irrefl 0)
  have hcut : ∀ k : ℕ, levelCutConductance isTree_natLineGraph 0 (halfLineConductance u) k =
      (u k : ℝ) := fun k ↦ by
    have hlvl : isTree_natLineGraph.levelFinset 0 k = {k} := by
      ext x; simp [isTree_natLineGraph.mem_levelFinset_iff, dist_natLineGraph_zero]
    have hch : isTree_natLineGraph.childrenFinset 0 k = {k + 1} := by
      ext y
      rw [isTree_natLineGraph.mem_childrenFinset_iff,
        isTree_natLineGraph.isChild_iff_adj_and_dist_eq, natLineGraph_adj,
        abs_eq (by norm_num : (0 : ℤ) ≤ 1), dist_natLineGraph_zero, dist_natLineGraph_zero]
      simp only [Finset.mem_singleton]; omega
    rw [levelCutConductance_apply, hlvl, Finset.sum_singleton, hch, Finset.sum_singleton,
      halfLineConductance_step_right]
  simp only [halfLineKernel_def]
  refine isRecurrent_of_not_summable_inv_levelCutConductance
    isTree_natLineGraph 0 (isLocallyFiniteConductance_halfLine u)
    (connected_conductanceSupportGraph_halfLine hu) hc_supp fun hsumm ↦ ?_
  simp only [hcut] at hsumm
  exact not_summable_inv_of_tendsto_log_div_lt_one (fun k _ ↦ NNReal.coe_pos.mpr (hu k)) hlt hw
    ((summable_nat_add_iff 1).mpr hsumm)

private lemma isTransient_halfLine_of_tendsto_log_gt_one {u : ℕ → ℝ≥0} {α : EReal}
    (hu : ∀ k, 0 < u k) (hgt : (1 : EReal) < α)
    (hw : Tendsto (fun n : ℕ ↦ ((Real.log (u n : ℝ) / Real.log n : ℝ) : EReal)) atTop (𝓝 α)) :
    (halfLineKernel u).IsTransient 0 := by
  simp only [halfLineKernel_def]
  refine isTransient_infConductanceKernel_of_ray_summable
    (isLocallyFiniteConductance_halfLine u) (connected_conductanceSupportGraph_halfLine hu)
    Function.injective_id rfl (fun n ↦ by simpa using hu n) ?_
  have hneg : -α < (-1 : EReal) := by
    rw [show (-1 : EReal) = -(1 : EReal) by rfl, EReal.neg_lt_neg_iff]; exact hgt
  have hw_inv : Tendsto (fun n : ℕ ↦ ((Real.log (1 / (u n : ℝ)) / Real.log n : ℝ) : EReal))
      atTop (𝓝 (-α)) :=
    hw.neg.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
      dsimp only; rw [one_div, Real.log_inv, neg_div, EReal.coe_neg])
  have hsumm_succ := (summable_and_tendsto_log_tailSum1_div_of_lt_neg_one_ereal
    (fun n _ ↦ (one_div_pos.mpr (NNReal.coe_pos.mpr (hu n))).le) hneg hw_inv).1
  simpa using (summable_nat_add_iff 1).mp (hsumm_succ.congr fun k ↦ by rw [one_div])

/-- **Remark 4(2) (half-line `ℤ^+` under Condition A)**: on `ℤ^+`, under `IsRandomWeightEnv Q r`,
`HasCondA Q r`, and `HasLogDrift Q r α`, `halfLineKernel (halfLineEdgeWeights r ω)` is recurrent
at `0` `Q`-a.s. if `α < 1` and transient at `0` `Q`-a.s. if `1 < α`. -/
theorem remark4_part2_halfLine_condA
    {Ω_w : Type*} [MeasurableSpace Ω_w] {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {r : ℕ → Ω_w → ℝ} {α : EReal}
    (henv : IsRandomWeightEnv Q r) (hA : HasCondA Q r) (hdrift : HasLogDrift Q r α) :
    (α < 1 → ∀ᵐ ω ∂Q, (halfLineKernel (halfLineEdgeWeights r ω)).IsRecurrent 0) ∧
    ((1 : EReal) < α → ∀ᵐ ω ∂Q, (halfLineKernel (halfLineEdgeWeights r ω)).IsTransient 0) := by
  have hlim : ∀ᵐ ω ∂Q, (∀ k, 0 < halfLineEdgeWeights r ω k) ∧
      Tendsto (fun n : ℕ ↦
        ((Real.log (halfLineEdgeWeights r ω n : ℝ) / Real.log n : ℝ) : EReal))
        atTop (𝓝 α) := by
    filter_upwards [ae_forall_pos_of_env henv, ae_tendsto_log_envWeight_div_log henv hA hdrift]
      with ω hr hw
    refine ⟨halfLineEdgeWeights_pos hr, hw.congr fun n ↦ ?_⟩
    rw [halfLineEdgeWeights_apply,
      Real.coe_toNNReal _ (envWeight_pos fun i hi ↦ hr i (Finset.mem_Icc.mp hi).1).le]
  exact ⟨fun hlt ↦ hlim.mono fun _ ⟨h1, h2⟩ ↦ isRecurrent_halfLine_of_tendsto_log_lt_one h1 hlt h2,
    fun hgt ↦ hlim.mono fun _ ⟨h1, h2⟩ ↦ isTransient_halfLine_of_tendsto_log_gt_one h1 hgt h2⟩

/-- **Remark 4(2) deterministic specialization (`w_n = n^α` on `ℤ^+`)**: for `w_0 = 1` and
`w_n = n^α`, the half-line random walk started at `0` is recurrent if `α < 1` and transient if
`α > 1`. -/
theorem remark4_part2_halfLine_power (α : ℝ) :
    (α < 1 →
      (halfLineKernel (fun n ↦ Real.toNNReal (powerEnvWeight α n))).IsRecurrent 0) ∧
    (1 < α →
      (halfLineKernel (fun n ↦ Real.toNNReal (powerEnvWeight α n))).IsTransient 0) :=
  ⟨fun hlt ↦ isRecurrent_halfLine_of_tendsto_log_lt_one
      (fun n ↦ Real.toNNReal_pos.mpr (powerEnvWeight_pos α n))
      (EReal.coe_lt_coe_iff.mpr hlt) (tendsto_log_toNNReal_powerEnvWeight α),
    fun hgt ↦ isTransient_halfLine_of_tendsto_log_gt_one
      (fun n ↦ Real.toNNReal_pos.mpr (powerEnvWeight_pos α n))
      (by rw [← EReal.coe_one, EReal.coe_lt_coe_iff]; exact hgt)
      (tendsto_log_toNNReal_powerEnvWeight α)⟩

end Remark4PowerAndHalfLine

/-! ### 6. Unconditional non-degenerate joint-hypothesis witnesses (`theorem1_witness`,
  `theorem2_witness`) -/

section JointWitnesses

private noncomputable def witnessTreeProb (n : ℕ) : unitInterval :=
  ⟨1 / (4 * ((n : ℝ) + 1)), by positivity,
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩

private noncomputable def witnessOffspringMeasure (n : ℕ) : Measure ℕ :=
  bernoulliMeasure (2 : ℕ) (1 : ℕ) (witnessTreeProb n)

private instance instIsProbabilityMeasureWitnessOffspring (n : ℕ) :
    IsProbabilityMeasure (witnessOffspringMeasure n) := by
  dsimp only [witnessOffspringMeasure]; infer_instance

private lemma hasBoundedOffspringSupport_witness :
    HasBoundedOffspringSupport witnessOffspringMeasure 2 := by
  rw [hasBoundedOffspringSupport_iff]
  refine ⟨by norm_num, fun n ↦ ?_⟩
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem (witnessTreeProb n)
    (Finset.measurableSet ({1, 2} : Finset ℕ)).compl (by simp) (by simp)

private lemma hasBPVETLogGrowth_witness :
    HasBPVETLogGrowth witnessOffspringMeasure ((1 / 4 : ℝ) : EReal) := by
  rw [hasBPVETLogGrowth_iff, EReal.tendsto_coe]
  let x : ℕ → ℝ := fun n ↦ 1 / (4 * ((n : ℝ) + 1))
  have hmean : ∀ n : ℕ, bpvetOffspringMean witnessOffspringMeasure n = 1 + x n := fun n ↦ by
    rw [bpvetOffspringMean_apply, witnessOffspringMeasure,
      integral_bernoulliMeasure (f := fun k : ℕ ↦ (k : ℝ))]
    simp only [smul_eq_mul, Nat.cast_ofNat, Nat.cast_one, witnessTreeProb, x]; ring
  have hx_zero : Tendsto x atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  have hnx : Tendsto (fun n : ℕ ↦ (n : ℝ) * x n) atTop (𝓝 (1 / 4)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (4 * (1 + 1 / (n : ℝ)))) atTop (𝓝 (1 / 4)) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (4 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop))) (by norm_num)
      rwa [add_zero, mul_one] at h
    refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp only [x]; field_simp [hn0]
  have hlow : Tendsto (fun n : ℕ ↦ ((n : ℝ) * x n) / (1 + x n)) atTop (𝓝 (1 / 4)) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 + x n) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hx_zero
    have h := hnx.div hden (by norm_num)
    rwa [add_zero, div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hnx
    (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ?_)
  · change ((n : ℝ) * x n) / (1 + x n) ≤ _
    rw [hmean n]
    have hx1 : 0 < 1 + x n := by positivity
    have hdiv : x n / (1 + x n) ≤ 1 - (1 + x n)⁻¹ := by
      rw [div_le_iff₀ hx1, sub_mul, one_mul, inv_mul_cancel₀ hx1.ne']; linarith
    calc ((n : ℝ) * x n) / (1 + x n)
        = (n : ℝ) * (x n / (1 + x n)) := by ring
      _ ≤ (n : ℝ) * Real.log (1 + x n) := mul_le_mul_of_nonneg_left
          (hdiv.trans (Real.one_sub_inv_le_log_of_pos hx1)) (Nat.cast_nonneg n)
  · rw [hmean n]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x n)
    rw [add_sub_cancel_left] at hlog
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)

private noncomputable def witnessEnvStepMeasure (α : ℝ) (n : ℕ) : Measure ℝ :=
  bernoulliMeasure (Real.exp ((α + 1) / (n : ℝ))) (Real.exp ((α - 1) / (n : ℝ)))
    ⟨1 / 2, by norm_num, by norm_num⟩

private instance instIsProbabilityMeasureWitnessEnvStep (α : ℝ) (n : ℕ) :
    IsProbabilityMeasure (witnessEnvStepMeasure α n) := by
  dsimp only [witnessEnvStepMeasure]; infer_instance

private lemma witnessCutsetProps (α : ℝ) :
    let Q := Measure.infinitePi (fun _ : ℕ × ℕ ↦ Measure.infinitePi (witnessEnvStepMeasure α))
    let r : ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ := fun n ω ↦ ω (0, 0) n
    let wRep : ℕ → ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ :=
      fun k ℓ ω ↦ envWeight (fun i ω' ↦ ω' (k, ℓ) i) k ω
    IsCutsetReplicaEnv Q r wRep ∧ HasCondAPrime Q r ∧ HasLogDrift Q r (α : EReal) := by
  intro Q r wRep
  have hpos : ∀ n ≥ 1, ∀ᵐ x ∂(witnessEnvStepMeasure α n), 0 < x := fun n _ ↦ by
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext; simp]
    exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Iic
      (by simp [Real.exp_pos]) (by simp [Real.exp_pos])
  obtain ⟨hrep, _⟩ := isCutsetReplicaEnv_infinitePi (witnessEnvStepMeasure α) hpos
  have hmp : MeasurePreserving (fun ω : (ℕ × ℕ) → (ℕ → ℝ) ↦ ω (0, 0)) Q
      (Measure.infinitePi (witnessEnvStepMeasure α)) :=
    measurePreserving_eval_infinitePi _ (0, 0)
  have hmp_n : ∀ n : ℕ, MeasurePreserving (r n) Q (witnessEnvStepMeasure α n) := fun n ↦
    (measurePreserving_eval_infinitePi (witnessEnvStepMeasure α) n).comp hmp
  have hsupp : ∀ n : ℕ, ∀ᵐ ω ∂Q,
      r n ω = Real.exp ((α + 1) / (n : ℝ)) ∨ r n ω = Real.exp ((α - 1) / (n : ℝ)) := fun n ↦ by
    have hmem : ∀ᵐ x : ℝ ∂(witnessEnvStepMeasure α n),
        x = Real.exp ((α + 1) / (n : ℝ)) ∨ x = Real.exp ((α - 1) / (n : ℝ)) := by
      rw [ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem _
        ((measurableSet_singleton _).union (measurableSet_singleton _)).compl (by simp) (by simp)
    exact (hmp_n n).quasiMeasurePreserving.ae hmem
  have hint : ∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q := fun n _ ↦ by
    refine Integrable.of_mem_Icc (-((|α| + 1) / (n : ℝ))) ((|α| + 1) / (n : ℝ))
      (Real.measurable_log.comp (hmp_n n).measurable).aemeasurable ?_
    filter_upwards [hsupp n] with ω hω
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rcases hω with h1 | h2
    · rw [h1, Real.log_exp, ← neg_div]
      exact ⟨div_le_div_of_nonneg_right (by linarith [neg_abs_le α]) hn0,
        div_le_div_of_nonneg_right (by linarith [le_abs_self α]) hn0⟩
    · rw [h2, Real.log_exp, ← neg_div]
      exact ⟨div_le_div_of_nonneg_right (by linarith [neg_abs_le α]) hn0,
        div_le_div_of_nonneg_right (by linarith [le_abs_self α]) hn0⟩
  have hint_eq : ∀ n ≥ 1, ∫ ω, Real.log (r n ω) ∂Q = α / (n : ℝ) := fun n _ ↦ by
    have hcomp : ∫ ω, Real.log (r n ω) ∂Q = ∫ x, Real.log x ∂(witnessEnvStepMeasure α n) :=
      (integral_map (hmp_n n).measurable.aemeasurable
        Real.measurable_log.aestronglyMeasurable).symm.trans (by rw [(hmp_n n).map_eq])
    rw [hcomp, witnessEnvStepMeasure, integral_bernoulliMeasure]
    simp only [smul_eq_mul, Real.log_exp]; ring
  have hA' : HasCondAPrime Q r := by
    refine hasCondAPrime_of_ae_abs_logIncrement_le hrep.isRandomWeightEnv hint
      (b := fun n ↦ 1 / (n : ℝ)) (fun n _ ↦ by positivity) (fun n hn ↦ ?_) ?_
    · filter_upwards [hsupp n] with ω hω
      rw [logIncrement_apply, hint_eq n hn]
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rcases hω with h1 | h2
      · rw [h1, Real.log_exp,
          show (α + 1) / (n : ℝ) - α / (n : ℝ) = 1 / (n : ℝ) by field_simp [hn0.ne']; ring,
          abs_of_pos (by positivity)]
      · rw [h2, Real.log_exp,
          show (α - 1) / (n : ℝ) - α / (n : ℝ) = -(1 / (n : ℝ)) by field_simp [hn0.ne']; ring,
          abs_neg, abs_of_pos (by positivity)]
    · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
          (Real.log 2)⁻¹)
      have hlog_ge : Real.log 2 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
        Real.log_le_log zero_lt_two (by exact_mod_cast (show 2 ≤ k + 2 by omega))
      rw [one_div_pow, inv_mul_eq_div, div_div, div_div]
      gcongr
  have hdrift : HasLogDrift Q r (α : EReal) := by
    rw [hasLogDrift_iff]
    refine ⟨hint, EReal.tendsto_coe.mpr (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))⟩
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp only; rw [hint_eq n hn]; field_simp [hn0]
  exact ⟨hrep, hA', hdrift⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 1 (`\label{theorem1}`)**:
constructs an explicit non-trivial `RSST` and independent cutset-replica environments satisfying
all hypotheses of `theorem1_rsst_rwre` in both the recurrent and transient regimes. -/
theorem theorem1_witness :
    ∃ (P : Measure (ℕ → ℕ)) (dPlus : ℕ → (ℕ → ℕ) → ℕ) (γ : EReal)
      (Q_rec : Measure ((ℕ × ℕ) → (ℕ → ℝ))) (r_rec : ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ)
      (wRep_rec : ℕ → ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ) (α_rec : EReal)
      (Q_tr : Measure ((ℕ × ℕ) → (ℕ → ℝ))) (r_tr : ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ)
      (wRep_tr : ℕ → ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ) (α_tr : EReal),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q_rec ∧ IsProbabilityMeasure Q_tr ∧
      IsRSST P dPlus 2 ∧ HasRSSTLogGrowth P dPlus γ ∧
      IsCutsetReplicaEnv Q_rec r_rec wRep_rec ∧ HasCondAPrime Q_rec r_rec ∧
      HasLogDrift Q_rec r_rec α_rec ∧ 0 < α_rec ∧ γ + α_rec < 1 ∧
      (∀ᵐ ω ∂(P.prod Q_rec), (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω.1)
        (fun k ℓ ↦ Real.toNNReal (wRep_rec k ℓ ω.2)))).IsRecurrent (.root _)) ∧
      IsCutsetReplicaEnv Q_tr r_tr wRep_tr ∧ HasCondAPrime Q_tr r_tr ∧
      HasLogDrift Q_tr r_tr α_tr ∧ 0 < α_tr ∧ (1 : EReal) < γ + α_tr ∧
      (∀ᵐ ω ∂(P.prod Q_tr), (infConductanceKernel (rsstConductance (fun n ↦ dPlus n ω.1)
        (fun k ℓ ↦ Real.toNNReal (wRep_tr k ℓ ω.2)))).IsTransient (.root _)) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi witnessOffspringMeasure
  let dPlus : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
  let γ : EReal := ((Real.log 2 / 4 : ℝ) : EReal)
  have hRSST : IsRSST P dPlus 2 := isRSST_iff.mpr ⟨by norm_num, fun n ↦ measurable_pi_apply n,
    iIndepFun_infinitePi (P := witnessOffspringMeasure) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id), fun n ↦
    (measurePreserving_eval_infinitePi witnessOffspringMeasure n).quasiMeasurePreserving.ae
      ((hasBoundedOffspringSupport_iff.mp hasBoundedOffspringSupport_witness).2 n)⟩
  have hγ : HasRSSTLogGrowth P dPlus γ := by
    rw [hasRSSTLogGrowth_iff, EReal.tendsto_coe]
    have hint : ∀ n : ℕ, ∫ ω, Real.log (dPlus n ω : ℝ) ∂P =
        Real.log 2 / (4 * ((n : ℝ) + 1)) := fun n ↦ by
      have hmp := measurePreserving_eval_infinitePi witnessOffspringMeasure n
      have hcomp : ∫ ω, Real.log (dPlus n ω : ℝ) ∂P =
          ∫ k : ℕ, Real.log (k : ℝ) ∂(witnessOffspringMeasure n) := by
        change ∫ ω, (fun k : ℕ ↦ Real.log (k : ℝ)) (Function.eval n ω) ∂P = _
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rw [hcomp, witnessOffspringMeasure, integral_bernoulliMeasure]
      simp only [smul_eq_mul, Nat.cast_ofNat, Nat.cast_one, Real.log_one, mul_zero, add_zero,
        witnessTreeProb]; ring
    have hlim : Tendsto (fun n : ℕ ↦ (Real.log 2 / 4) * (1 / (1 + 1 / (n : ℝ))))
        atTop (𝓝 (Real.log 2 / 4)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
        (by norm_num)).const_mul (Real.log 2 / 4)
      rwa [add_zero, div_one, mul_one] at h
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp only; rw [hint n]; field_simp [hn0]
  obtain ⟨hrep_rec, hA'_rec, hdrift_rec⟩ := witnessCutsetProps (1 / 4)
  obtain ⟨hrep_tr, hA'_tr, hdrift_tr⟩ := witnessCutsetProps 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hlt_rec : γ + ((1 / 4 : ℝ) : EReal) < 1 := by
    rw [← EReal.coe_add, ← EReal.coe_one, EReal.coe_lt_coe_iff]; linarith
  have hgt_tr : (1 : EReal) < γ + (1 : EReal) := by
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  exact ⟨P, dPlus, γ, _, _, _, ((1 / 4 : ℝ) : EReal), _, _, _, (1 : EReal),
    inferInstance, inferInstance, inferInstance, hRSST, hγ, hrep_rec, hA'_rec, hdrift_rec,
    by norm_num, hlt_rec,
    (theorem1_rsst_rwre hRSST hγ hrep_rec hA'_rec hdrift_rec (by norm_num)).1 hlt_rec,
    hrep_tr, hA'_tr, hdrift_tr, by norm_num, hgt_tr,
    (theorem1_rsst_rwre hRSST hγ hrep_tr hA'_tr hdrift_tr (by norm_num)).2 hgt_tr⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 2 (`\label{theorem2}`)**:
constructs an explicit non-trivial `BPVET` offspring law and independent cutset-replica
environments satisfying all hypotheses of `theorem2_bpvet_rwre` in both regimes. -/
theorem theorem2_witness :
    ∃ (μ : ℕ → Measure ℕ) (γ_v : EReal)
      (Q_rec : Measure ((ℕ × ℕ) → (ℕ → ℝ))) (r_rec : ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ)
      (wRep_rec : ℕ → ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ) (α_rec : EReal)
      (Q_tr : Measure ((ℕ × ℕ) → (ℕ → ℝ))) (r_tr : ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ)
      (wRep_tr : ℕ → ℕ → ((ℕ × ℕ) → (ℕ → ℝ)) → ℝ) (α_tr : EReal),
      (∀ n, IsProbabilityMeasure (μ n)) ∧ IsProbabilityMeasure Q_rec ∧
      IsProbabilityMeasure Q_tr ∧ HasBoundedOffspringSupport μ 2 ∧ HasBPVETLogGrowth μ γ_v ∧
      IsCutsetReplicaEnv Q_rec r_rec wRep_rec ∧ HasCondAPrime Q_rec r_rec ∧
      HasLogDrift Q_rec r_rec α_rec ∧ γ_v + α_rec < 1 ∧
      (∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q_rec), (infConductanceKernel (bpvetConductance ω.1
        (fun k ℓ ↦ Real.toNNReal (wRep_rec k ℓ ω.2)))).IsRecurrent (aliveRoot ω.1)) ∧
      IsCutsetReplicaEnv Q_tr r_tr wRep_tr ∧ HasCondAPrime Q_tr r_tr ∧
      HasLogDrift Q_tr r_tr α_tr ∧ (1 : EReal) < γ_v + α_tr ∧
      (∀ᵐ ω ∂((bpvetTreeMeasure μ).prod Q_tr), (infConductanceKernel (bpvetConductance ω.1
        (fun k ℓ ↦ Real.toNNReal (wRep_tr k ℓ ω.2)))).IsTransient (aliveRoot ω.1)) := by
  have hD := hasBoundedOffspringSupport_witness
  have hγ := hasBPVETLogGrowth_witness
  obtain ⟨hrep_rec, hA'_rec, hdrift_rec⟩ := witnessCutsetProps (1 / 4)
  obtain ⟨hrep_tr, hA'_tr, hdrift_tr⟩ := witnessCutsetProps 1
  have hlt_rec : ((1 / 4 : ℝ) : EReal) + ((1 / 4 : ℝ) : EReal) < 1 := by
    rw [← EReal.coe_add, ← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num
  have hgt_tr : (1 : EReal) < ((1 / 4 : ℝ) : EReal) + (1 : EReal) := by
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    norm_num
  exact ⟨witnessOffspringMeasure, ((1 / 4 : ℝ) : EReal), _, _, _, ((1 / 4 : ℝ) : EReal),
    _, _, _, (1 : EReal), inferInstance, inferInstance, inferInstance, hD, hγ,
    hrep_rec, hA'_rec, hdrift_rec, hlt_rec,
    (theorem2_bpvet_rwre hD hγ hrep_rec hA'_rec hdrift_rec (by simp)).1 hlt_rec,
    hrep_tr, hA'_tr, hdrift_tr, hgt_tr,
    (theorem2_bpvet_rwre hD hγ hrep_tr hA'_tr hdrift_tr (by simp)).2 hgt_tr⟩

end JointWitnesses

end Papers.arxiv_2609_30648
