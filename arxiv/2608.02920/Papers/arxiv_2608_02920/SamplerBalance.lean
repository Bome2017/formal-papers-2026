module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Nir, David Peleg, "Diameter-Free
   Distributed Frequency Control for Graph Coloring in the CONGEST Model", arXiv:2608.02920,
   https://arxiv.org/abs/2608.02920. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02920.Defs
public import Papers.arxiv_2608_02920.ProbTools
public import Papers.arxiv_2608_02920.Dobrushin
public import Papers.arxiv_2608_02920.LocalMetropolis
public import Papers.arxiv_2608_02920.LocalMetropolisMixing
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Procedure `Sampler_Balance`: Two-Sided Frequency Control (Sections 3.2–3.4)

This module formalizes Algorithm 1 (`Sampler_Balance`), **Lemma 3.2**
(`lem:uniform-color-frequency`), **Theorem 3.3** (`thm:sampler-balance`), and **Theorem A**
of Amit Nir and David Peleg, *"Diameter-Free Distributed Frequency Control for Graph Coloring
in the CONGEST Model"* (`arXiv:2608.02920`), unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2608_02920.samplerChi`, `Papers.arxiv_2608_02920.samplerZeta`,
  `Papers.arxiv_2608_02920.samplerAlpha`, `Papers.arxiv_2608_02920.samplerGamma`,
  `Papers.arxiv_2608_02920.samplerRsamp`, `Papers.arxiv_2608_02920.samplerB`,
  `Papers.arxiv_2608_02920.samplerRounds`: parameters of Algorithm 1 (Eqs. 7 and 10).
* `Papers.arxiv_2608_02920.availableKernel`,
  `Papers.arxiv_2608_02920.coloringDobrushinMatrix`: conditional available-color kernel
  (Eq. `eq:available-kernel`) and Dobrushin interdependence matrix for `π_χ`.
* `Papers.arxiv_2608_02920.samplerBalanceProtocol`: faithful `(samplerRounds + 1)`-round
  `CONGEST` implementation of Algorithm 1 (Lazy Local Metropolis rounds + 1 local verification
  round declaring local failure on monochromatic edges).

## Main results

* `Papers.arxiv_2608_02920.expect_colorFreq_uniformProper`,
  `Papers.arxiv_2608_02920.uniform_color_frequency_upper`,
  `Papers.arxiv_2608_02920.uniform_color_frequency_lower`: **Lemma 3.2**
  (`lem:uniform-color-frequency`, Eqs. `eq:sampler-upper-tail` and `eq:sampler-lower-tail`).
* `Papers.arxiv_2608_02920.sampler_balance_explicit`,
  `Papers.arxiv_2608_02920.sampler_balance_asymptotic_bound`,
  `Papers.arxiv_2608_02920.sampler_balance_relative`,
  `Papers.arxiv_2608_02920.sampler_balance_congest_complexity`: **Theorem 3.3**
  (`thm:sampler-balance`), parts (a) and (b), explicit and asymptotic bounds, and diameter-free
  `CONGEST` and sequential work complexities.
* `Papers.arxiv_2608_02920.thmA_sampler_balance`: **Theorem A** (Section 1.3).
-/

public section

namespace Papers.arxiv_2608_02920

open scoped ENNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

/-! ### Algorithm 1 Parameters (Sections 3.2–3.3) -/

/-- Palette size `χ = ⌈(2 + δ) Δ⌉` used by `Sampler_Balance` (Section 3.2). -/
noncomputable def samplerChi {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℝ) : ℕ :=
  ⌈(2 + δ) * (G.maxDegree : ℝ)⌉₊

/-- Target total-variation error `ζ = n^{-(λ + 4)}` used by `Sampler_Balance` (Section 3.2). -/
noncomputable def samplerZeta (n : ℕ) (lam : ℝ) : ℝ :=
  (n : ℝ) ^ (-(lam + 4))

/-- Dobrushin contraction parameter `α = Δ / (χ - Δ)` (Eq. `eq:dobrushin-parameters`). -/
noncomputable def samplerAlpha (Δ χ : ℕ) : ℝ :=
  (Δ : ℝ) / ((χ : ℝ) - (Δ : ℝ))

/-- Dobrushin contraction gap `γ = 1 - α` (Eq. `eq:dobrushin-parameters`). -/
noncomputable def samplerGamma (Δ χ : ℕ) : ℝ :=
  1 - samplerAlpha Δ χ

/-- Tail exponent budget `R_samp = (λ + 4) ln n + ln(2 χ)` (Eq. `eq:sampler-additive-error`). -/
noncomputable def samplerRsamp (n χ : ℕ) (lam : ℝ) : ℝ :=
  (lam + 4) * Real.log (n : ℝ) + Real.log (2 * (χ : ℝ))

/-- Explicit additive balance error
`B_χ = √(8 σ_χ R_samp / γ) + 2 R_samp / γ` (Eq. `eq:sampler-additive-error`). -/
noncomputable def samplerB (n Δ χ : ℕ) (lam : ℝ) : ℝ :=
  Real.sqrt (8 * idealFreq n χ * samplerRsamp n χ lam / samplerGamma Δ χ) +
    2 * samplerRsamp n χ lam / samplerGamma Δ χ

/-- Number of Lazy Local Metropolis rounds `⌈C_δ (ln n + ln(1 / ζ))⌉₊` executed in Algorithm 1. -/
noncomputable def samplerRounds (n : ℕ) (δ lam : ℝ) : ℕ :=
  ⌈samplerConst δ * (Real.log (n : ℝ) + Real.log (1 / samplerZeta n lam))⌉₊

/-- Formula for `samplerChi G δ`. -/
theorem samplerChi_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℝ) :
    samplerChi G δ = ⌈(2 + δ) * (G.maxDegree : ℝ)⌉₊ := by
  rw [samplerChi]

/-- Formula for `samplerRsamp n χ lam`. -/
theorem samplerRsamp_eq (n χ : ℕ) (lam : ℝ) :
    samplerRsamp n χ lam = (lam + 4) * Real.log (n : ℝ) + Real.log (2 * (χ : ℝ)) := by
  rw [samplerRsamp]

/-- Basic inequality `(2 + δ) Δ ≤ samplerChi G δ`. -/
theorem mul_maxDegree_le_samplerChi {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) :
    (2 + δ) * (G.maxDegree : ℝ) ≤ (samplerChi G δ : ℝ) :=
  Nat.le_ceil _

/-- Strict palette bound `G.maxDegree < samplerChi G δ` under `δ > 0` and `Δ ≥ 1`. -/
theorem maxDegree_lt_samplerChi {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 < δ) (hΔ : 1 ≤ G.maxDegree) :
    G.maxDegree < samplerChi G δ := by
  have h1 := mul_maxDegree_le_samplerChi G δ
  have hΔR : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hlt : (G.maxDegree : ℝ) < (samplerChi G δ : ℝ) := by nlinarith
  exact_mod_cast hlt

/-- Positivity `0 < samplerChi G δ` under `δ > 0` and `Δ ≥ 1`. -/
theorem samplerChi_pos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℝ} (hδ : 0 < δ) (hΔ : 1 ≤ G.maxDegree) : 0 < samplerChi G δ :=
  Nat.zero_lt_of_lt (maxDegree_lt_samplerChi G hδ hΔ)

/-- Upper bound `samplerAlpha Δ χ ≤ 1 / (1 + δ)` whenever `(2 + δ) Δ ≤ χ` and `1 ≤ Δ`. -/
theorem samplerAlpha_le {Δ χ : ℕ} {δ : ℝ} (hδ : 0 < δ) (hΔ : 1 ≤ Δ)
    (hχ : (2 + δ) * (Δ : ℝ) ≤ (χ : ℝ)) :
    samplerAlpha Δ χ ≤ 1 / (1 + δ) := by
  rw [samplerAlpha]
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hsub : (1 + δ) * (Δ : ℝ) ≤ (χ : ℝ) - (Δ : ℝ) := by linarith
  have hdenom : 0 < (χ : ℝ) - (Δ : ℝ) := by nlinarith
  rw [div_le_div_iff₀ hdenom (by linarith : (0 : ℝ) < 1 + δ)]
  nlinarith

/-- Strict upper bound `samplerAlpha Δ χ < 1` whenever `(2 + δ) Δ ≤ χ` and `1 ≤ Δ`. -/
theorem samplerAlpha_lt_one {Δ χ : ℕ} {δ : ℝ} (hδ : 0 < δ) (hΔ : 1 ≤ Δ)
    (hχ : (2 + δ) * (Δ : ℝ) ≤ (χ : ℝ)) :
    samplerAlpha Δ χ < 1 := by
  refine (samplerAlpha_le hδ hΔ hχ).trans_lt ?_
  rw [div_lt_one (by linarith)]
  linarith

/-- Lower bound `δ / (1 + δ) ≤ samplerGamma Δ χ` whenever `(2 + δ) Δ ≤ χ` and `1 ≤ Δ`. -/
theorem samplerGamma_ge {Δ χ : ℕ} {δ : ℝ} (hδ : 0 < δ) (hΔ : 1 ≤ Δ)
    (hχ : (2 + δ) * (Δ : ℝ) ≤ (χ : ℝ)) :
    δ / (1 + δ) ≤ samplerGamma Δ χ := by
  rw [samplerGamma]
  have hα := samplerAlpha_le hδ hΔ hχ
  have h1 : 1 - 1 / (1 + δ) = δ / (1 + δ) := by
    have hne : (1 + δ : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Positivity `0 < samplerGamma Δ χ` whenever `(2 + δ) Δ ≤ χ` and `1 ≤ Δ`. -/
theorem samplerGamma_pos {Δ χ : ℕ} {δ : ℝ} (hδ : 0 < δ) (hΔ : 1 ≤ Δ)
    (hχ : (2 + δ) * (Δ : ℝ) ≤ (χ : ℝ)) :
    0 < samplerGamma Δ χ :=
  lt_of_lt_of_le (by positivity) (samplerGamma_ge hδ hΔ hχ)

/-- Bounds `0 < samplerZeta n lam < 1` for `n ≥ 2` and `lam ≥ 1`. -/
theorem samplerZeta_pos_lt_one {n : ℕ} {lam : ℝ} (hn : 2 ≤ n) (hlam : 1 ≤ lam) :
    0 < samplerZeta n lam ∧ samplerZeta n lam < 1 := by
  rw [samplerZeta]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg hn1 (by linarith)

/-! ### Lemma 3.2: Frequency Concentration under `π_χ` (Section 3.3) -/

/-- Available-color conditional kernel `κ_v(x) = Unif(P_v(x))` where
`P_v(x) = [χ] \ {x_u | u ∈ N(v)}` (Eq. `eq:available-kernel`). -/
noncomputable def availableKernel {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ) (v : V) (x : V → Fin χ) : PMF (Fin χ) :=
  uniformOfFinset (G.allowedColors x v) (G.allowedColors_nonempty hχ x v)

/-- `availableKernel` is a conditional kernel for the uniform proper coloring measure `π_χ`. -/
theorem isConditionalKernel_availableKernel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ) :
    IsConditionalKernel (uniformProperColoring G χ hχ) (availableKernel G χ hχ) := by
  classical
  rw [isConditionalKernel_iff]
  refine ⟨fun v x y hxy => ?_, fun v x => ?_⟩
  · have hall : G.allowedColors x v = G.allowedColors y v :=
      G.allowedColors_congr fun u huv => hxy u (G.ne_of_adj huv).symm
    simp only [availableKernel]
    congr 1
  · -- Check Bayes' rule on feasible vs. infeasible boundary configurations `x_{-v}`.
    by_cases hfeas : ∀ u w : V, G.Adj u w → u ≠ v → w ≠ v → x u ≠ x w
    · have hprop_iff : ∀ a : Fin χ,
          G.IsProperColoring (Function.update x v a) ↔ a ∈ G.allowedColors x v := by
        intro a
        rw [SimpleGraph.isProperColoring_iff, SimpleGraph.mem_allowedColors]
        constructor
        · intro h u huv
          have hne := h u v huv.symm
          rwa [Function.update_of_ne (G.ne_of_adj huv).symm, Function.update_self] at hne
        · intro h u w huw
          rcases eq_or_ne u v with rfl | hu
          · rw [Function.update_self, Function.update_of_ne (G.ne_of_adj huw).symm]
            exact (h w huw).symm
          · rcases eq_or_ne w v with rfl | hw
            · rw [Function.update_of_ne hu, Function.update_self]
              exact h u huw.symm
            · rw [Function.update_of_ne hu, Function.update_of_ne hw]
              exact hfeas u w huw hu hw
      have hx_iff : G.IsProperColoring x ↔ x v ∈ G.allowedColors x v := by
        simpa [Function.update_eq_self] using hprop_iff (x v)
      have hsum : (∑ a : Fin χ, uniformProperColoring G χ hχ (Function.update x v a)) =
          ((G.allowedColors x v).card : ℝ≥0∞) *
            ((G.properColorings χ).card : ℝ≥0∞)⁻¹ := by
        have hterm : ∀ a : Fin χ,
            uniformProperColoring G χ hχ (Function.update x v a) =
              if a ∈ G.allowedColors x v then ((G.properColorings χ).card : ℝ≥0∞)⁻¹ else 0 := by
          intro a
          simp only [uniformProperColoring_eq, uniformOfFinset_apply,
            SimpleGraph.mem_properColorings]
          by_cases ha : a ∈ G.allowedColors x v
          · rw [ite_eq_left ((hprop_iff a).mpr ha), ite_eq_left ha]
          · rw [ite_eq_right (mt (hprop_iff a).mp ha), ite_eq_right ha]
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 3
        ext a
        simp
      rw [hsum]
      simp only [uniformProperColoring_eq, uniformOfFinset_apply, SimpleGraph.mem_properColorings,
        availableKernel]
      have hcard_ne : ((G.allowedColors x v).card : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (G.allowedColors_nonempty hχ x v).card_pos.ne'
      have hcard_top : ((G.allowedColors x v).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      by_cases hmem : x v ∈ G.allowedColors x v
      · rw [ite_eq_left (hx_iff.mpr hmem), ite_eq_left hmem,
          mul_comm _ ((G.properColorings χ).card : ℝ≥0∞)⁻¹,
          mul_assoc, ENNReal.mul_inv_cancel hcard_ne hcard_top, mul_one]
      · rw [ite_eq_right (mt hx_iff.mp hmem), ite_eq_right hmem, mul_zero]
    · push Not at hfeas
      obtain ⟨u, w, huw, huv, hwv, hxu_eq⟩ := hfeas
      have hnot_upd : ∀ a : Fin χ, ¬ G.IsProperColoring (Function.update x v a) := by
        intro a hprop
        have hne := (SimpleGraph.isProperColoring_iff G).mp hprop u w huw
        rw [Function.update_of_ne huv, Function.update_of_ne hwv] at hne
        exact hne hxu_eq
      have hnot_x : ¬ G.IsProperColoring x := by
        simpa [Function.update_eq_self] using hnot_upd (x v)
      have hzero_x : uniformProperColoring G χ hχ x = 0 := by
        simp only [uniformProperColoring_eq, uniformOfFinset_apply, SimpleGraph.mem_properColorings,
          ite_eq_right hnot_x]
      have hzero_sum : ∑ a : Fin χ, uniformProperColoring G χ hχ (Function.update x v a) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        simp only [uniformProperColoring_eq, uniformOfFinset_apply, SimpleGraph.mem_properColorings,
          ite_eq_right (hnot_upd a)]
      rw [hzero_x, hzero_sum, zero_mul]

/-- Dobrushin interdependence matrix `A_{vu} = 1 / (χ - deg(v))` for `v ~ u` and `0` otherwise
(Lemma 3.2 proof). -/
noncomputable def coloringDobrushinMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (χ : ℕ) (v u : V) : ℝ :=
  if G.Adj v u then 1 / ((χ : ℝ) - (G.degree v : ℝ)) else 0

/-- Single-coordinate total-variation bound for `availableKernel`: changing a single coordinate
`u` changes `availableKernel G χ hχ v` by at most `coloringDobrushinMatrix G χ v u`. -/
private theorem dist_availableKernel_update {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} (hχ : G.maxDegree < χ)
    (v u : V) (x : V → Fin χ) (c : Fin χ) :
    dist (availableKernel G χ hχ v x) (availableKernel G χ hχ v (Function.update x u c)) ≤
      coloringDobrushinMatrix G χ v u := by
  classical
  rw [coloringDobrushinMatrix]
  by_cases hadj : G.Adj v u
  · rw [ite_eq_left hadj]
    set A := G.allowedColors x v
    set B := G.allowedColors (Function.update x u c) v
    have hA : A.Nonempty := G.allowedColors_nonempty hχ x v
    have hB : B.Nonempty := G.allowedColors_nonempty hχ (Function.update x u c) v
    have hdeg_lt : G.degree v < χ := lt_of_le_of_lt (G.degree_le_maxDegree v) hχ
    have hm_pos : 0 < χ - G.degree v := by omega
    have hcard_le : ∀ z : V → Fin χ, χ - G.degree v ≤ (G.allowedColors z v).card := by
      intro z
      have h1 : ((G.neighborFinset v).image z).card ≤ G.degree v :=
        Finset.card_image_le.trans (G.card_neighborFinset_eq_degree v).le
      have h2 := Finset.le_card_sdiff ((G.neighborFinset v).image z) Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at h2
      have hEq : G.allowedColors z v = Finset.univ \ (G.neighborFinset v).image z := by
        ext a; simp [SimpleGraph.mem_allowedColors, SimpleGraph.mem_neighborFinset]
      rw [hEq]
      omega
    have hAB : (A \ B).card ≤ 1 := by
      have hsub : A \ B ⊆ {c} := by
        intro a ha
        rw [Finset.mem_sdiff, SimpleGraph.mem_allowedColors, SimpleGraph.mem_allowedColors] at ha
        obtain ⟨haA, haB⟩ := ha
        push Not at haB
        obtain ⟨w, hvw, hwc⟩ := haB
        rcases eq_or_ne w u with rfl | hwu
        · rw [Function.update_self] at hwc
          exact Finset.mem_singleton.mpr hwc.symm
        · rw [Function.update_of_ne hwu] at hwc
          exact absurd hwc (haA w hvw)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hBA : (B \ A).card ≤ 1 := by
      have hsub : B \ A ⊆ {x u} := by
        intro a ha
        rw [Finset.mem_sdiff, SimpleGraph.mem_allowedColors, SimpleGraph.mem_allowedColors] at ha
        obtain ⟨haB, haA⟩ := ha
        push Not at haA
        obtain ⟨w, hvw, hwa⟩ := haA
        rcases eq_or_ne w u with rfl | hwu
        · exact Finset.mem_singleton.mpr hwa.symm
        · have hne := haB w hvw
          rw [Function.update_of_ne hwu] at hne
          exact absurd hwa hne
      exact (Finset.card_le_card hsub).trans (by simp)
    have hdist := dist_uniformOfFinset_le hA hB hm_pos (hcard_le x) (hcard_le _) hBA hAB
    have hcast : ((χ - G.degree v : ℕ) : ℝ) = (χ : ℝ) - (G.degree v : ℝ) :=
      Nat.cast_sub hdeg_lt.le
    simpa [availableKernel, A, B, hcast] using hdist
  · rw [ite_eq_right hadj]
    have hall : G.allowedColors x v = G.allowedColors (Function.update x u c) v :=
      G.allowedColors_congr fun w hvw => by
        have hwu : w ≠ u := fun h => hadj (h ▸ hvw)
        rw [Function.update_of_ne hwu]
    have heq : availableKernel G χ hχ v x = availableKernel G χ hχ v (Function.update x u c) := by
      simp only [availableKernel]
      congr 1
    rw [heq, dist_self]

/-- `coloringDobrushinMatrix G χ` is a Dobrushin interdependence matrix for `availableKernel`. -/
theorem isDobrushinMatrix_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} (hχ : G.maxDegree < χ) :
    IsDobrushinMatrix (availableKernel G χ hχ) (coloringDobrushinMatrix G χ) := by
  classical
  rw [isDobrushinMatrix_iff]
  refine ⟨fun v u => ?_, fun v => ?_, fun v x y => ?_⟩
  · rw [coloringDobrushinMatrix]
    split_ifs
    · have hdeg_lt : (G.degree v : ℝ) < (χ : ℝ) := by
        exact_mod_cast lt_of_le_of_lt (G.degree_le_maxDegree v) hχ
      have hsub : 0 < (χ : ℝ) - (G.degree v : ℝ) := by linarith
      positivity
    · exact le_rfl
  · simp [coloringDobrushinMatrix]
  · -- Induction on the number of differing coordinates `u ≠ v`.
    suffices ∀ k : ℕ, ∀ x y : V → Fin χ,
        ((Finset.univ.erase v).filter fun u => x u ≠ y u).card ≤ k →
        dist (availableKernel G χ hχ v x) (availableKernel G χ hχ v y) ≤
          ∑ u ∈ Finset.univ.erase v, if x u ≠ y u then coloringDobrushinMatrix G χ v u else 0 from
      this (Fintype.card V) x y
        ((Finset.card_le_univ _).trans (by simp))
    intro k
    induction k with
    | zero =>
      intro x y hk
      have hall : ∀ u, u ≠ v → x u = y u := by
        intro u huv
        by_contra hne
        have hmem : u ∈ (Finset.univ.erase v).filter fun w => x w ≠ y w :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩, hne⟩
        have hpos : 0 < ((Finset.univ.erase v).filter fun w => x w ≠ y w).card :=
          Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      have heq : availableKernel G χ hχ v x = availableKernel G χ hχ v y :=
        (isConditionalKernel_iff.mp (isConditionalKernel_availableKernel G χ hχ)).1 v x y hall
      rw [heq, dist_self]
      refine Finset.sum_nonneg fun u _ => ?_
      split_ifs
      · rw [coloringDobrushinMatrix]
        split_ifs
        · have hdeg_lt : (G.degree v : ℝ) < (χ : ℝ) := by
            exact_mod_cast lt_of_le_of_lt (G.degree_le_maxDegree v) hχ
          have hsub : 0 < (χ : ℝ) - (G.degree v : ℝ) := by linarith
          positivity
        · exact le_rfl
      · exact le_rfl
    | succ k ih =>
      intro x y hk
      set D := (Finset.univ.erase v).filter fun u => x u ≠ y u
      by_cases hemp : D = ∅
      · exact ih x y (by change D.card ≤ k; rw [hemp]; simp)
      · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hu₀_er : u₀ ∈ Finset.univ.erase v := (Finset.mem_filter.mp hu₀).1
        have hu₀_ne : x u₀ ≠ y u₀ := (Finset.mem_filter.mp hu₀).2
        set z := Function.update x u₀ (y u₀)
        have hDz : ((Finset.univ.erase v).filter fun u => z u ≠ y u) = D.erase u₀ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase, D]
          by_cases hu : u = u₀
          · subst hu; simp [z]
          · simp [z, hu]
        have hcard_z : ((Finset.univ.erase v).filter fun u => z u ≠ y u).card ≤ k := by
          rw [hDz, Finset.card_erase_of_mem hu₀]
          omega
        have hstep1 := dist_availableKernel_update G hχ v u₀ x (y u₀)
        have hstep2 := ih z y hcard_z
        have hsum_eq :
            coloringDobrushinMatrix G χ v u₀ +
              (∑ u ∈ Finset.univ.erase v,
                if z u ≠ y u then coloringDobrushinMatrix G χ v u else 0) =
              ∑ u ∈ Finset.univ.erase v,
                if x u ≠ y u then coloringDobrushinMatrix G χ v u else 0 := by
          rw [← Finset.add_sum_erase _ _ hu₀_er, ← Finset.add_sum_erase _ _ hu₀_er]
          rw [ite_eq_right (by simp [z]), ite_eq_left hu₀_ne, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
          rw [show z u = x u from Function.update_of_ne hne (y u₀) x]
        linarith [dist_triangle (availableKernel G χ hχ v x) (availableKernel G χ hχ v z)
          (availableKernel G χ hχ v y)]

/-- Row-sum norm bound `‖A‖_∞ ≤ α = Δ / (χ - Δ)`. -/
theorem matrixNormInf_coloring_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {χ : ℕ} (hχ : G.maxDegree < χ) :
    matrixNormInf (coloringDobrushinMatrix G χ) ≤ samplerAlpha G.maxDegree χ := by
  have hχΔ : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := by
    have : (G.maxDegree : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
    linarith
  refine matrixNormInf_le (by rw [samplerAlpha]; positivity) fun v => ?_
  have hrow : ∑ u : V, coloringDobrushinMatrix G χ v u =
      (G.degree v : ℝ) / ((χ : ℝ) - (G.degree v : ℝ)) := by
    simp only [coloringDobrushinMatrix, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun u => G.Adj v u).card = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree v]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hcard, mul_one_div]
  rw [hrow, samplerAlpha]
  have hdeg_le : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast G.degree_le_maxDegree v
  have hsub_v : 0 < (χ : ℝ) - (G.degree v : ℝ) := by linarith
  rw [div_le_div_iff₀ hsub_v hχΔ]
  nlinarith

/-- Column-sum norm bound `‖A‖_1 ≤ α = Δ / (χ - Δ)`. -/
theorem matrixNormOne_coloring_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {χ : ℕ} (hχ : G.maxDegree < χ) :
    matrixNormOne (coloringDobrushinMatrix G χ) ≤ samplerAlpha G.maxDegree χ := by
  have hχΔ : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := by
    have : (G.maxDegree : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
    linarith
  refine matrixNormOne_le (by rw [samplerAlpha]; positivity) fun u => ?_
  calc ∑ v : V, coloringDobrushinMatrix G χ v u
      ≤ ∑ v : V, if G.Adj u v then 1 / ((χ : ℝ) - (G.maxDegree : ℝ)) else 0 := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [coloringDobrushinMatrix]
        by_cases huv : G.Adj u v
        · rw [ite_eq_left huv.symm, ite_eq_left huv]
          have hdeg_le : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) := by
            exact_mod_cast G.degree_le_maxDegree v
          exact one_div_le_one_div_of_le hχΔ (by linarith)
        · rw [ite_eq_right (fun h => huv h.symm), ite_eq_right huv]
    _ = (G.degree u : ℝ) / ((χ : ℝ) - (G.maxDegree : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hcard : (Finset.univ.filter fun v => G.Adj u v).card = G.degree u := by
          rw [← G.card_neighborFinset_eq_degree u]
          congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hcard]
    _ ≤ samplerAlpha G.maxDegree χ := by
        rw [samplerAlpha]
        exact div_le_div_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree u) hχΔ.le

/-- Every color frequency `Φ_i(x) = colorFreq x i` is `(1, 0)`-`*`-self-bounding
(Lemma 3.2 proof). -/
theorem isStarSelfBounding_colorFreq {V : Type*} [Fintype V] {χ : ℕ} (i : Fin χ) :
    IsStarSelfBounding (fun x : V → Fin χ => (colorFreq x i : ℝ)) := by
  classical
  rw [isStarSelfBounding_iff]
  refine ⟨fun _ => Nat.cast_nonneg _, fun v x => if x v = i then (1 : ℝ) else 0,
    fun v x => by dsimp only; split_ifs <;> norm_num, fun x y => ?_, fun x => ?_⟩
  · set Sx := Finset.univ.filter fun v : V => x v = i
    set Sy := Finset.univ.filter fun v : V => y v = i
    have hnat : Sx.card ≤ Sy.card + (Sx \ Sy).card := by
      have h1 : Sx ⊆ Sy ∪ (Sx \ Sy) := fun v hv => by
        by_cases h : v ∈ Sy
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have hsub : Sx \ Sy ⊆ (Finset.univ.filter fun v : V => x v ≠ y v).filter fun v => x v = i := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Sx, Sy] at hv ⊢
      exact ⟨by intro heq; exact hv.2 (heq ▸ hv.1), hv.1⟩
    have hsum : ∑ v ∈ Finset.univ.filter (fun v : V => x v ≠ y v),
        (if x v = i then (1 : ℝ) else 0) =
        (((Finset.univ.filter fun v : V => x v ≠ y v).filter fun v => x v = i).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hdiff : (Sx.card : ℝ) - (Sy.card : ℝ) ≤ ((Sx \ Sy).card : ℝ) := by
      have : (Sx.card : ℝ) ≤ (Sy.card : ℝ) + ((Sx \ Sy).card : ℝ) := by exact_mod_cast hnat
      linarith
    have hle : ((Sx \ Sy).card : ℝ) ≤
        (((Finset.univ.filter fun v : V => x v ≠ y v).filter fun v => x v = i).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [colorFreq_eq_card_filter, colorFreq_eq_card_filter, hsum]
    linarith
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, colorFreq_eq_card_filter]

/-- **Lemma 3.2, mean (`lem:uniform-color-frequency`)**: Under `π_χ`, every color `i` has
expected frequency `E[Φ_i(X)] = σ_χ = n / χ`. -/
theorem expect_colorFreq_uniformProper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} (hχ : G.maxDegree < χ) (i : Fin χ) :
    pmfExpect (uniformProperColoring G χ hχ) (fun x => (colorFreq x i : ℝ)) =
      idealFreq (Fintype.card V) χ := by
  classical
  set π := uniformProperColoring G χ hχ
  have hχpos : 0 < χ := Nat.zero_lt_of_lt hχ
  -- Color-name permutations preserve `π_χ`, so all colors have the same expected frequency.
  have hsymm : ∀ j : Fin χ,
      pmfExpect π (fun x => (colorFreq x j : ℝ)) = pmfExpect π (fun x => (colorFreq x i : ℝ)) := by
    intro j
    set σ : Equiv.Perm (Fin χ) := Equiv.swap i j
    set Φ : (V → Fin χ) ≃ (V → Fin χ) :=
      { toFun := fun x v => σ (x v)
        invFun := fun x v => σ.symm (x v)
        left_inv := fun x => funext fun v => σ.symm_apply_apply (x v)
        right_inv := fun x => funext fun v => σ.apply_symm_apply (x v) }
    have hpres : ∀ x : V → Fin χ, π (Φ x) = π x := by
      intro x
      have hprop : G.IsProperColoring (Φ x) ↔ G.IsProperColoring x := by
        simp only [SimpleGraph.isProperColoring_iff]
        exact forall_congr' fun u => forall_congr' fun w => imp_congr_right fun _ =>
          σ.injective.ne_iff
      simp only [π, uniformProperColoring_eq, uniformOfFinset_apply,
        SimpleGraph.mem_properColorings, hprop]
    rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
    calc ∑ x : V → Fin χ, (π x).toReal * (colorFreq x j : ℝ)
        = ∑ x : V → Fin χ, (π (Φ x)).toReal * (colorFreq (Φ x) j : ℝ) :=
          (Equiv.sum_comp Φ fun x => (π x).toReal * (colorFreq x j : ℝ)).symm
      _ = ∑ x : V → Fin χ, (π x).toReal * (colorFreq x i : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hpres x, show colorFreq (Φ x) j = colorFreq x i by
            rw [show Φ x = fun v => σ (x v) from rfl, colorFreq_comp_perm]
            simp [σ]]
  have hsum : ∑ j : Fin χ, pmfExpect π (fun x => (colorFreq x j : ℝ)) = (Fintype.card V : ℝ) := by
    rw [← pmfExpect_sum]
    have hpt : (fun x : V → Fin χ => ∑ j : Fin χ, (colorFreq x j : ℝ)) =
        fun _ => (Fintype.card V : ℝ) := by
      funext x
      rw [← Nat.cast_sum, sum_colorFreq_eq_card]
    rw [hpt, pmfExpect_const]
  simp_rw [hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [idealFreq_eq_div, eq_div_iff (by exact_mod_cast hχpos.ne')]
  linarith

/-- **Lemma 3.2, upper tail (`lem:uniform-color-frequency`, Eq. `eq:sampler-upper-tail`)**:
For `χ > 2 Δ` (so `α = Δ / (χ - Δ) < 1`, `γ = 1 - α > 0`), every color `i` and `t ≥ 0` satisfy
`P_{π_χ}[Φ_i(X) ≥ σ_χ + t] ≤ exp(-γ t² / (2 (σ_χ + t)))`. -/
theorem uniform_color_frequency_upper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} (hχ : 2 * G.maxDegree < χ)
    (i : Fin χ) {t : ℝ} (ht : 0 ≤ t) :
    ((uniformProperColoring G χ (by omega)).toOuterMeasure
        {x : V → Fin χ | idealFreq (Fintype.card V) χ + t ≤ (colorFreq x i : ℝ)}).toReal ≤
      Real.exp (-(samplerGamma G.maxDegree χ * t ^ 2 /
        (2 * (idealFreq (Fintype.card V) χ + t)))) := by
  have hχ_gt : G.maxDegree < χ := by omega
  have hα_lt : samplerAlpha G.maxDegree χ < 1 := by
    rw [samplerAlpha]
    have h1 : (2 * G.maxDegree : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
    have hsub : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := by linarith
    rw [div_lt_one hsub]
    linarith
  have hA1 : matrixNormOne (coloringDobrushinMatrix G χ) < 1 :=
    (matrixNormOne_coloring_le G hχ_gt).trans_lt hα_lt
  have hΓ_ge : samplerGamma G.maxDegree χ ≤ 1 - matrixNormOne (coloringDobrushinMatrix G χ) := by
    rw [samplerGamma]
    linarith [matrixNormOne_coloring_le G hχ_gt]
  have hpaulin := paulin_self_bounding_upper (isConditionalKernel_availableKernel G χ hχ_gt)
    (isDobrushinMatrix_coloring G hχ_gt) hA1 (isStarSelfBounding_colorFreq i) ht
  rw [expect_colorFreq_uniformProper G hχ_gt i] at hpaulin
  refine hpaulin.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hdenom : 0 ≤ 2 * (idealFreq (Fintype.card V) χ + t) := by
    have := idealFreq_nonneg (Fintype.card V) χ
    linarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΓ_ge (sq_nonneg t)) hdenom

/-- **Lemma 3.2, lower tail (`lem:uniform-color-frequency`, Eq. `eq:sampler-lower-tail`)**:
For `χ > 2 Δ` (so `γ = 1 - α > 0`), every color `i` and `t ≥ 0` satisfy
`P_{π_χ}[Φ_i(X) ≤ σ_χ - t] ≤ exp(-γ t² / (8 σ_χ))`. -/
theorem uniform_color_frequency_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ} (hχ : 2 * G.maxDegree < χ)
    (i : Fin χ) {t : ℝ} (ht : 0 ≤ t) :
    ((uniformProperColoring G χ (by omega)).toOuterMeasure
        {x : V → Fin χ | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - t}).toReal ≤
      Real.exp (-(samplerGamma G.maxDegree χ * t ^ 2 /
        (8 * idealFreq (Fintype.card V) χ))) := by
  have hχ_gt : G.maxDegree < χ := by omega
  have hα_lt : samplerAlpha G.maxDegree χ < 1 := by
    rw [samplerAlpha]
    have h1 : (2 * G.maxDegree : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
    have hsub : 0 < (χ : ℝ) - (G.maxDegree : ℝ) := by linarith
    rw [div_lt_one hsub]
    linarith
  have hA1 : matrixNormOne (coloringDobrushinMatrix G χ) < 1 :=
    (matrixNormOne_coloring_le G hχ_gt).trans_lt hα_lt
  have hΓ_ge : samplerGamma G.maxDegree χ ≤ 1 - matrixNormOne (coloringDobrushinMatrix G χ) := by
    rw [samplerGamma]
    linarith [matrixNormOne_coloring_le G hχ_gt]
  have hpaulin := paulin_self_bounding_lower (isConditionalKernel_availableKernel G χ hχ_gt)
    (isDobrushinMatrix_coloring G hχ_gt) hA1 (isStarSelfBounding_colorFreq i) ht
  rw [expect_colorFreq_uniformProper G hχ_gt i] at hpaulin
  refine hpaulin.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hdenom : 0 ≤ 8 * idealFreq (Fintype.card V) χ := by
    have := idealFreq_nonneg (Fintype.card V) χ
    linarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΓ_ge (sq_nonneg t)) hdenom

/-! ### Algorithm 1 (`Sampler_Balance`) as a Synchronous CONGEST Protocol -/

/-- Local properness verification map (final lines of Algorithm 1): vertex `v` outputs `some (x v)`
if no neighbor shares its color, and `none` (local failure) if it is an endpoint of a
monochromatic edge. -/
noncomputable def samplerVerifyMap {V : Type*} {χ : ℕ} (G : SimpleGraph V) (x : V → Fin χ)
    (v : V) : Option (Fin χ) :=
  @ite (Option (Fin χ)) (∀ u : V, G.Adj v u → x u ≠ x v) (Classical.propDecidable _)
    (some (x v)) none

/-- No vertex declares local failure under `samplerVerifyMap G x` iff `x` is a proper coloring. -/
theorem samplerVerifyMap_all_isSome_iff {V : Type*} {χ : ℕ} {G : SimpleGraph V} {x : V → Fin χ} :
    (∀ v : V, (samplerVerifyMap G x v).isSome) ↔ G.IsProperColoring x := by
  classical
  rw [SimpleGraph.isProperColoring_iff]
  constructor
  · intro h u v huv
    have hv := h v
    simp only [samplerVerifyMap] at hv
    by_cases hok : ∀ w : V, G.Adj v w → x w ≠ x v
    · exact hok u huv.symm
    · rw [ite_eq_right hok] at hv
      simp at hv
  · intro hx v
    have hok : ∀ w : V, G.Adj v w → x w ≠ x v := fun w hvw => hx w v hvw.symm
    simp [samplerVerifyMap, ite_eq_left hok]

/-- When `x` is proper, `partialToTotal (samplerVerifyMap G x) hfull = x`. -/
theorem partialToTotal_samplerVerifyMap {V : Type*} {χ : ℕ} {G : SimpleGraph V} {x : V → Fin χ}
    (hfull : ∀ v : V, (samplerVerifyMap G x v).isSome) :
    partialToTotal (samplerVerifyMap G x) hfull = x := by
  classical
  have hx := samplerVerifyMap_all_isSome_iff.mp hfull
  funext v
  apply Option.some.inj
  rw [some_partialToTotal]
  have hok : ∀ w : V, G.Adj v w → x w ≠ x v := fun w hvw =>
    (SimpleGraph.isProperColoring_iff G).mp hx w v hvw.symm
  simp [samplerVerifyMap, ite_eq_left hok]

/-- A single Lazy Local Metropolis sampling round lifted to state `Fin χ × Bool` (preserving the
verification flag as `true`). -/
private noncomputable def samplerStepRound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : ℕ) (hχ : 0 < χ) (δ : ℝ) (hδ : 0 < δ) :
    CongestRound G (Fin χ × Bool) (Bool × Fin χ) (Fin χ × Option (Fin χ)) :=
  let R := llmCongestRound G χ hχ (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)
  { randDist := fun st => R.randDist st.1
    send := fun st r => R.send st.1 r
    encode := R.encode
    encode_injective := R.encode_injective
    update := fun v st rv recv => (R.update v st.1 rv recv, true)
    update_local := fun v st rv m₁ m₂ hloc => by
      congr 1
      exact R.update_local v st.1 rv m₁ m₂ hloc }

/-- Final 1-round neighbor verification round of Algorithm 1: every vertex sends its final color
`(st.1, none)` to its neighbors and sets its local validity flag to `false` iff any neighbor
holds the same color. -/
private noncomputable def samplerVerifyRound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : ℕ) (hχ : 0 < χ) (δ : ℝ) (hδ : 0 < δ) :
    CongestRound G (Fin χ × Bool) (Bool × Fin χ) (Fin χ × Option (Fin χ)) where
  randDist _ := llmVertexRand χ hχ (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)
  send st _ := (st.1, none)
  encode := encodeLLMMsg
  encode_injective := encodeLLMMsg_injective χ
  update v st _ recv :=
    (st.1, @decide (∀ u : V, G.Adj v u → (recv u).1 ≠ st.1) (Classical.propDecidable _))
  update_local v st _ m₁ m₂ hloc := by
    classical
    congr 1
    have hiff : (∀ u : V, G.Adj v u → (m₁ u).1 ≠ st.1) ↔
        (∀ u : V, G.Adj v u → (m₂ u).1 ≠ st.1) := by
      refine forall_congr' fun u => imp_congr_right fun hu => ?_
      rw [hloc u hu]
    by_cases hp : ∀ u : V, G.Adj v u → (m₁ u).1 ≠ st.1
    · rw [@decide_eq_true _ (Classical.propDecidable _) hp,
        @decide_eq_true _ (Classical.propDecidable _) (hiff.mp hp)]
    · rw [@decide_eq_false _ (Classical.propDecidable _) hp,
        @decide_eq_false _ (Classical.propDecidable _) (mt hiff.mpr hp)]

/-- **Algorithm 1 (`Sampler_Balance`)** as a synchronous randomized `CONGEST` protocol running for
`samplerRounds n δ lam + 1` rounds with `≤ 2 * Nat.clog 2 χ + 1` bits per edge. Each vertex
outputs `some c` if its local verification passes and `none` (local `failure`) if it is an
endpoint of a monochromatic edge. -/
noncomputable def samplerBalanceProtocol {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ lam : ℝ) (hδ : 0 < δ) (hΔ : 1 ≤ G.maxDegree) :
    CongestProtocol G (Fin (samplerChi G δ) × Bool) (Bool × Fin (samplerChi G δ))
      (Fin (samplerChi G δ) × Option (Fin (samplerChi G δ))) (Option (Fin (samplerChi G δ))) where
  rounds := samplerRounds (Fintype.card V) δ lam + 1
  round t :=
    if t.val < samplerRounds (Fintype.card V) δ lam then
      samplerStepRound G (samplerChi G δ) (samplerChi_pos G hδ hΔ) δ hδ
    else
      samplerVerifyRound G (samplerChi G δ) (samplerChi_pos G hδ hΔ) δ hδ
  output st := if st.2 then some st.1 else none

/-- Bandwidth bound of `samplerBalanceProtocol`: at most `2 * Nat.clog 2 χ + 1` bits per edge. -/
theorem samplerBalanceProtocol_hasBandwidthLe {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ lam : ℝ} (hδ : 0 < δ) (hΔ : 1 ≤ G.maxDegree) :
    (samplerBalanceProtocol G δ lam hδ hΔ).HasBandwidthLe
      (2 * Nat.clog 2 (samplerChi G δ) + 1) := by
  rw [CongestProtocol.hasBandwidthLe_iff]
  intro t
  rw [CongestRound.hasMsgBitsLe_iff]
  intro st r
  dsimp only [samplerBalanceProtocol]
  split_ifs
  · exact (CongestRound.hasMsgBitsLe_iff.mp
      (llmCongestRound_hasMsgBitsLe G (samplerChi G δ) (samplerChi_pos G hδ hΔ)
        (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ))) st.1 r
  · exact length_encodeLLMMsg_le _

/-- Exact output law of `samplerBalanceProtocol`: equals `samplerRounds` steps of
`lazyLocalMetropolisChain` followed by `samplerVerifyMap`. -/
theorem samplerBalanceProtocol_run_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ lam : ℝ} (hδ : 0 < δ) (hΔ : 1 ≤ G.maxDegree)
    (x₀ : V → Fin (samplerChi G δ)) :
    let χ := samplerChi G δ
    let P := lazyLocalMetropolisChain G χ (samplerChi_pos G hδ hΔ)
      (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)
    (samplerBalanceProtocol G δ lam hδ hΔ).run (fun v => (x₀ v, true)) =
      ((P ^ samplerRounds (Fintype.card V) δ lam) x₀).map (samplerVerifyMap G) := by
  classical
  intro χ P
  set T := samplerRounds (Fintype.card V) δ lam
  set proto := samplerBalanceProtocol G δ lam hδ hΔ
  have hprefix : ∀ k : ℕ, (hk : k ≤ T) →
      proto.runPrefix (fun v => (x₀ v, true)) k
        (show k ≤ proto.rounds from Nat.le_succ_of_le hk) =
        ((P ^ k) x₀).map (fun x v => (x v, true)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [CongestProtocol.runPrefix_zero, pow_zero]
      change PMF.pure (fun v => (x₀ v, true)) = (PMF.pure x₀).map (fun x v => (x v, true))
      rw [PMF.pure_map]
    | succ k ih =>
      intro hk
      rw [CongestProtocol.runPrefix_succ proto _ k
            (show k + 1 ≤ proto.rounds from Nat.le_succ_of_le hk),
        ih (Nat.le_of_succ_le hk), PMF.bind_map, pow_succ_apply]
      have hround : proto.round ⟨k, show k < proto.rounds from Nat.le_succ_of_le hk⟩ =
          samplerStepRound G χ (samplerChi_pos G hδ hΔ) δ hδ := by
        dsimp only [proto, samplerBalanceProtocol]
        exact ite_eq_left (by omega)
      rw [hround, PMF.map_bind]
      congr 1
      funext x
      dsimp only [Function.comp_def]
      rw [CongestRound.step_eq]
      have hllm := llmCongestRound_step_eq G χ (samplerChi_pos G hδ hΔ)
        (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ) x
      rw [CongestRound.step_eq] at hllm
      calc (pi fun v : V => (samplerStepRound G χ (samplerChi_pos G hδ hΔ) δ hδ).randDist
                (x v, true)).map
              (fun r v => (samplerStepRound G χ (samplerChi_pos G hδ hΔ) δ hδ).update v
                (x v, true) (r v) fun u =>
                (samplerStepRound G χ (samplerChi_pos G hδ hΔ) δ hδ).send (x u, true) (r u))
          = ((pi fun v : V => (llmCongestRound G χ (samplerChi_pos G hδ hΔ)
                (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)).randDist (x v)).map
              (fun r v => (llmCongestRound G χ (samplerChi_pos G hδ hΔ)
                (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)).update v (x v) (r v)
                fun u => (llmCongestRound G χ (samplerChi_pos G hδ hΔ)
                  (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)).send (x u) (r u))).map
              (fun y v => (y v, true)) := by
            rw [PMF.map_comp]; rfl
        _ = (P.step x).map (fun y v => (y v, true)) := by rw [hllm]
  rw [CongestProtocol.run_eq]
  have hrun_last : proto.runPrefix (fun v => (x₀ v, true)) proto.rounds le_rfl =
      (proto.runPrefix (fun v => (x₀ v, true)) T (show T ≤ proto.rounds from Nat.le_succ T)).bind
        (proto.round ⟨T, show T < proto.rounds from Nat.lt_succ_self T⟩).step :=
    CongestProtocol.runPrefix_succ proto (fun v => (x₀ v, true)) T le_rfl
  rw [hrun_last, hprefix T le_rfl]
  have hlast : proto.round ⟨T, show T < proto.rounds from Nat.lt_succ_self T⟩ =
      samplerVerifyRound G χ (samplerChi_pos G hδ hΔ) δ hδ := by
    dsimp only [proto, samplerBalanceProtocol]
    exact ite_eq_right (Nat.lt_irrefl T)
  rw [hlast, PMF.map_bind, PMF.bind_map]
  change ((P ^ T) x₀).bind (fun x =>
      ((samplerVerifyRound G χ (samplerChi_pos G hδ hΔ) δ hδ).step (fun v => (x v, true))).map
        (fun st v => proto.output (st v))) =
    ((P ^ T) x₀).bind (fun x => PMF.pure (samplerVerifyMap G x))
  congr 1
  funext x
  rw [CongestRound.step_eq, PMF.map_comp]
  have hconst : ((fun st v => proto.output (st v)) ∘
      fun r : V → Bool × Fin χ => fun v : V =>
        (samplerVerifyRound G χ (samplerChi_pos G hδ hΔ) δ hδ).update v (x v, true) (r v)
          fun u => (samplerVerifyRound G χ (samplerChi_pos G hδ hΔ) δ hδ).send
            (x u, true) (r u)) =
      fun _ => samplerVerifyMap G x := by
    funext r v
    simp only [Function.comp_def, proto, samplerBalanceProtocol, samplerVerifyRound,
      samplerVerifyMap, decide_eq_true_eq]
    by_cases hok : ∀ u : V, G.Adj v u → x u ≠ x v
    · rw [ite_eq_left hok, ite_eq_left hok]
    · rw [ite_eq_right hok, ite_eq_right hok]
  rw [hconst]
  exact PMF.map_const _ _

/-! ### Helper Union-Bound Lemma and Theorem 3.3 / Theorem A -/

/-- Real-valued finite union bound on `PMF.toOuterMeasure`. -/
private theorem toOuterMeasure_iUnion_toReal_le {α ι : Type*} [Finite α] [Fintype ι]
    (p : PMF α) (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i : ι, E i)).toReal ≤ ∑ i : ι, (p.toOuterMeasure (E i)).toReal := by
  classical
  let _ := Fintype.ofFinite α
  have h1 : p.toOuterMeasure (⋃ i : ι, E i) ≤ ∑ i : ι, p.toOuterMeasure (E i) := by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ ⋃ i : ι, E i
    · rw [Set.indicator_of_mem ha]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      calc p a = (E i).indicator (⇑p) a := (Set.indicator_of_mem hi _).symm
        _ ≤ ∑ j : ι, (E j).indicator (⇑p) a :=
          Finset.single_le_sum (f := fun j => (E j).indicator (⇑p) a) (fun _ _ => bot_le)
            (Finset.mem_univ i)
    · rw [Set.indicator_of_notMem ha]; exact bot_le
  have htop : ∀ i ∈ (Finset.univ : Finset ι), p.toOuterMeasure (E i) ≠ ⊤ :=
    fun i _ => toOuterMeasure_ne_top p (E i)
  calc (p.toOuterMeasure (⋃ i : ι, E i)).toReal
      ≤ (∑ i : ι, p.toOuterMeasure (E i)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr htop) h1
    _ = ∑ i : ι, (p.toOuterMeasure (E i)).toReal := ENNReal.toReal_sum htop

/-- Shared total-variation transfer and failure-probability assembly for Theorem 3.3 (a) and (b):
given a uniform tail bound `≤ exp(-R_samp)` on both upper and lower deviations by `t ≥ 0` under
`π_χ`, Algorithm 1 succeeds with probability `≥ 1 - n^{-λ}` and outputs a proper `t`-additively
balanced coloring (no vertex declares local failure). -/
private theorem sampler_balance_of_tail_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ lam t : ℝ} (hδ : 0 < δ) (hlam : 1 ≤ lam)
    (hΔ : 1 ≤ G.maxDegree)
    (hup : ∀ i : Fin (samplerChi G δ),
      ((uniformProperColoring G (samplerChi G δ) (maxDegree_lt_samplerChi G hδ hΔ)).toOuterMeasure
        {x | idealFreq (Fintype.card V) (samplerChi G δ) + t ≤ (colorFreq x i : ℝ)}).toReal ≤
        Real.exp (-samplerRsamp (Fintype.card V) (samplerChi G δ) lam))
    (hlo : ∀ i : Fin (samplerChi G δ),
      ((uniformProperColoring G (samplerChi G δ) (maxDegree_lt_samplerChi G hδ hΔ)).toOuterMeasure
        {x | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) (samplerChi G δ) - t}).toReal ≤
        Real.exp (-samplerRsamp (Fintype.card V) (samplerChi G δ) lam))
    (x₀ : V → Fin (samplerChi G δ)) :
    1 - (Fintype.card V : ℝ) ^ (-lam) ≤
      (((samplerBalanceProtocol G δ lam hδ hΔ).run (fun v => (x₀ v, true))).toOuterMeasure
        {out | ∃ hfull : ∀ v, (out v).isSome,
          IsAdditivelyBalanced G t (partialToTotal out hfull)}).toReal := by
  classical
  let χ := samplerChi G δ
  let outPMF := (samplerBalanceProtocol G δ lam hδ hΔ).run (fun v => (x₀ v, true))
  have hn2 : 2 ≤ Fintype.card V := card_verts_ge_two_of_maxDegree_pos G hΔ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hχ_pos : 0 < χ := samplerChi_pos G hδ hΔ
  have hχ_gt : G.maxDegree < χ := maxDegree_lt_samplerChi G hδ hΔ
  have hχ_ge : (2 + δ) * (G.maxDegree : ℝ) ≤ (χ : ℝ) := mul_maxDegree_le_samplerChi G δ
  set P := lazyLocalMetropolisChain G χ hχ_pos (pDelta δ) (pDelta_nonneg hδ) (pDelta_le_one δ)
  set T := samplerRounds (Fintype.card V) δ lam
  set ν := (P ^ T) x₀
  set π := uniformProperColoring G χ hχ_gt
  set ζ := samplerZeta (Fintype.card V) lam
  obtain ⟨hζ0, hζ1⟩ := samplerZeta_pos_lt_one hn2 hlam
  -- Fact 3.1 gives `dist ν π ≤ ζ`.
  have ht_ge : samplerConst δ * (Real.log (Fintype.card V : ℝ) + Real.log (1 / ζ)) ≤ (T : ℝ) :=
    Nat.le_ceil _
  have htvd : dist ν π ≤ ζ :=
    (distributed_coloring_sampler G hδ hχ_pos hχ_ge hζ0 hζ1 ht_ge x₀).1
  -- Compute `2 χ exp(-R_samp) = n^{-(λ + 4)} = ζ`.
  have h2χ_exp : 2 * (χ : ℝ) * Real.exp (-samplerRsamp (Fintype.card V) χ lam) = ζ := by
    have h2χpos : (0 : ℝ) < 2 * (χ : ℝ) := by positivity
    rw [samplerRsamp, neg_add, Real.exp_add, Real.exp_neg (Real.log (2 * (χ : ℝ))),
      Real.exp_log h2χpos]
    have hpow : Real.exp (-((lam + 4) * Real.log (Fintype.card V : ℝ))) = ζ := by
      dsimp only [ζ]
      rw [samplerZeta, Real.rpow_def_of_pos hn_pos]
      congr 1; ring
    rw [hpow, mul_comm ζ _, ← mul_assoc, mul_inv_cancel₀ h2χpos.ne', one_mul]
  -- Event `E_good = {x | IsAdditivelyBalanced G t x}` has probability `≥ 1 - ζ` under `π`.
  set E_good : Set (V → Fin χ) := {x | IsAdditivelyBalanced G t x}
  set E_bad : Set (V → Fin χ) :=
    ⋃ i : Fin χ,
      ({x | idealFreq (Fintype.card V) χ + t ≤ (colorFreq x i : ℝ)} ∪
        {x | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - t})
  have hunion_le : ∀ A B : Set (V → Fin χ),
      π.toOuterMeasure (A ∪ B) ≤ π.toOuterMeasure A + π.toOuterMeasure B := fun A B => by
    simp only [PMF.toOuterMeasure_apply, tsum_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hA : x ∈ A
    · rw [Set.indicator_of_mem (Or.inl hA), Set.indicator_of_mem hA]
      exact le_self_add
    · by_cases hB : x ∈ B
      · rw [Set.indicator_of_mem (Or.inr hB), Set.indicator_of_notMem hA,
          Set.indicator_of_mem hB, zero_add]
      · rw [Set.indicator_of_notMem (by rintro (h | h) <;> contradiction),
          Set.indicator_of_notMem hA, Set.indicator_of_notMem hB, add_zero]
  have hπ_bad : (π.toOuterMeasure E_bad).toReal ≤ ζ := by
    have hu := toOuterMeasure_iUnion_toReal_le π fun i : Fin χ =>
      {x : V → Fin χ | idealFreq (Fintype.card V) χ + t ≤ (colorFreq x i : ℝ)} ∪
        {x : V → Fin χ | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - t}
    refine hu.trans ?_
    calc ∑ i : Fin χ, (π.toOuterMeasure
            ({x | idealFreq (Fintype.card V) χ + t ≤ (colorFreq x i : ℝ)} ∪
              {x | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - t})).toReal
        ≤ ∑ i : Fin χ, (2 * Real.exp (-samplerRsamp (Fintype.card V) χ lam)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hunion := hunion_le
            {x | idealFreq (Fintype.card V) χ + t ≤ (colorFreq x i : ℝ)}
            {x | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - t}
          have hreal : (π.toOuterMeasure
              ({x | idealFreq (Fintype.card V) χ + t ≤ (colorFreq x i : ℝ)} ∪
                {x | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - t})).toReal ≤
              (π.toOuterMeasure
                {x | idealFreq (Fintype.card V) χ + t ≤ (colorFreq x i : ℝ)}).toReal +
              (π.toOuterMeasure
                {x | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - t}).toReal := by
            rw [← ENNReal.toReal_add (toOuterMeasure_ne_top π _) (toOuterMeasure_ne_top π _)]
            exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨toOuterMeasure_ne_top π _, toOuterMeasure_ne_top π _⟩) hunion
          linarith [hup i, hlo i]
      _ = 2 * (χ : ℝ) * Real.exp (-samplerRsamp (Fintype.card V) χ lam) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = ζ := h2χ_exp
  have hπ_good : 1 - ζ ≤ (π.toOuterMeasure E_good).toReal := by
    have hcomp : E_goodᶜ ⊆ E_bad ∪ {x | ¬ G.IsProperColoring x} := by
      intro x hx
      simp only [Set.mem_compl_iff, E_good, Set.mem_ofPred_eq, isAdditivelyBalanced_iff,
        not_and_or, not_forall, not_le] at hx
      rcases hx with hnotprop | ⟨i, hi⟩
      · exact Or.inr hnotprop
      · refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
        rw [lt_abs] at hi
        rcases hi with hhi | hlo'
        · exact Or.inl (show idealFreq (Fintype.card V) χ + t ≤ (colorFreq x i : ℝ) by linarith)
        · exact Or.inr (show (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - t by linarith)
    have hπ_imp : (π.toOuterMeasure {x : V → Fin χ | ¬ G.IsProperColoring x}).toReal = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      have hzero : ∑ x : V → Fin χ,
          ({x : V → Fin χ | ¬ G.IsProperColoring x}).indicator (⇑π) x = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : G.IsProperColoring x
        · rw [Set.indicator_of_notMem (by simpa using hx)]
        · rw [Set.indicator_of_mem (by simpa using hx)]
          exact (PMF.apply_eq_zero_iff π x).mpr (by
            rw [mem_support_uniformProperColoring]; exact hx)
      rw [hzero, ENNReal.toReal_zero]
    have hcompl_le : (π.toOuterMeasure E_goodᶜ).toReal ≤ ζ := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨toOuterMeasure_ne_top π _, toOuterMeasure_ne_top π _⟩)
        ((π.toOuterMeasure.mono hcomp).trans (hunion_le _ _))
      rw [ENNReal.toReal_add (toOuterMeasure_ne_top π _) (toOuterMeasure_ne_top π _), hπ_imp,
        add_zero] at h1
      exact h1.trans hπ_bad
    have hsum1 : (π.toOuterMeasure E_good).toReal + (π.toOuterMeasure E_goodᶜ).toReal = 1 := by
      have h1 : π.toOuterMeasure E_good + π.toOuterMeasure E_goodᶜ = 1 := by
        simp only [PMF.toOuterMeasure_apply, tsum_fintype, ← Finset.sum_add_distrib]
        have hpt : ∀ x : V → Fin χ,
            E_good.indicator (⇑π) x + E_goodᶜ.indicator (⇑π) x = π x := fun x => by
          by_cases hx : x ∈ E_good
          · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (by simpa using hx), add_zero]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx, zero_add]
        simp_rw [hpt]
        have htsum := π.tsum_coe
        rwa [tsum_fintype] at htsum
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_add (toOuterMeasure_ne_top π _) (toOuterMeasure_ne_top π _),
        ENNReal.toReal_one] at h2
    linarith
  -- Transfer via Fact 2.1 (`event_comparison`).
  have hν_good : 1 - 2 * ζ ≤ (ν.toOuterMeasure E_good).toReal := by
    have htr := event_comparison (ν := ν) (ν' := π) (E := E_good) hπ_good
    linarith
  -- Show `2 * ζ ≤ n^{-λ}` for `n ≥ 2`.
  have h2ζ_le : 2 * ζ ≤ (Fintype.card V : ℝ) ^ (-lam) := by
    have hpow : ζ = (Fintype.card V : ℝ) ^ (-lam) * ((Fintype.card V : ℝ) ^ (4 : ℕ))⁻¹ := by
      dsimp only [ζ]
      rw [samplerZeta, show -(lam + 4) = -lam + -(4 : ℝ) by ring, Real.rpow_add hn_pos,
        Real.rpow_neg hn_pos.le (4 : ℝ),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn4 : (16 : ℝ) ≤ (Fintype.card V : ℝ) ^ (4 : ℕ) := by
      have hn2R : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (Fintype.card V : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2R 4
    have hinv : 2 * ((Fintype.card V : ℝ) ^ (4 : ℕ))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by linarith)]
      linarith
    have hnn : 0 ≤ (Fintype.card V : ℝ) ^ (-lam) := (Real.rpow_pos_of_pos hn_pos _).le
    calc 2 * ζ = (Fintype.card V : ℝ) ^ (-lam) * (2 * ((Fintype.card V : ℝ) ^ (4 : ℕ))⁻¹) := by
          rw [hpow]; ring
      _ ≤ (Fintype.card V : ℝ) ^ (-lam) * 1 := mul_le_mul_of_nonneg_left hinv hnn
      _ = (Fintype.card V : ℝ) ^ (-lam) := mul_one _
  -- Push forward from `ν` to `outPMF = ν.map (samplerVerifyMap G)`.
  have hout_eq : outPMF = ν.map (samplerVerifyMap G) :=
    samplerBalanceProtocol_run_eq G hδ hΔ x₀
  set E_out : Set (V → Option (Fin χ)) :=
    {out | ∃ hfull : ∀ v, (out v).isSome, IsAdditivelyBalanced G t (partialToTotal out hfull)}
  have hpush : ν.toOuterMeasure E_good ≤ outPMF.toOuterMeasure E_out := by
    rw [hout_eq]
    have hpre : E_good ⊆ (samplerVerifyMap G) ⁻¹' E_out := by
      intro x hx
      have hfull : ∀ v, (samplerVerifyMap G x v).isSome :=
        samplerVerifyMap_all_isSome_iff.mpr (isAdditivelyBalanced_iff.mp hx).1
      refine ⟨hfull, ?_⟩
      rwa [partialToTotal_samplerVerifyMap hfull]
    calc ν.toOuterMeasure E_good
        ≤ ν.toOuterMeasure ((samplerVerifyMap G) ⁻¹' E_out) := ν.toOuterMeasure.mono hpre
      _ = (ν.map (samplerVerifyMap G)).toOuterMeasure E_out := by
          simp only [PMF.toOuterMeasure_apply, tsum_fintype]
          have h1 : ∀ y : V → Option (Fin χ),
              E_out.indicator (⇑(ν.map (samplerVerifyMap G))) y =
                ∑ x : V → Fin χ,
                  if y = samplerVerifyMap G x then ((samplerVerifyMap G) ⁻¹' E_out).indicator (⇑ν) x
                  else 0 := by
            intro y
            by_cases hy : y ∈ E_out
            · rw [Set.indicator_of_mem hy, PMF.map_apply, tsum_fintype]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hxy : y = samplerVerifyMap G x
              · rw [ite_eq_left hxy, ite_eq_left hxy,
                  Set.indicator_of_mem (by simpa [← hxy] using hy)]
              · rw [ite_eq_right hxy, ite_eq_right hxy]
            · rw [Set.indicator_of_notMem hy]
              symm
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hxy : y = samplerVerifyMap G x
              · rw [ite_eq_left hxy, Set.indicator_of_notMem (by simpa [← hxy] using hy)]
              · rw [ite_eq_right hxy]
          simp_rw [h1]
          rw [Finset.sum_comm]
          symm
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (samplerVerifyMap G x)]
          · rw [ite_eq_left rfl]
          · intro y _ hy; rw [ite_eq_right hy]
          · intro h; exact absurd (Finset.mem_univ _) h
  have hpushR := ENNReal.toReal_mono (toOuterMeasure_ne_top outPMF E_out) hpush
  linarith

/-- **Theorem 3.3, part (a) (`thm:sampler-balance`, Eq. `eq:sampler-explicit-bound`)**:
For `δ > 0`, `λ ≥ 1`, and `Δ ≥ 1` (which implies `n ≥ 2`), Algorithm 1 (`samplerBalanceProtocol`)
outputs, with probability at least `1 - n^{-λ}`, no local failure and a proper
`B_χ`-additively balanced `χ`-coloring (where `χ = ⌈(2 + δ) Δ⌉`), so that every color `i`
satisfies `max {0, σ_χ - B_χ} ≤ f(i) ≤ σ_χ + B_χ`. -/
theorem sampler_balance_explicit {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ lam : ℝ} (hδ : 0 < δ) (hlam : 1 ≤ lam)
    (hΔ : 1 ≤ G.maxDegree) (x₀ : V → Fin (samplerChi G δ)) :
    let χ := samplerChi G δ
    let B := samplerB (Fintype.card V) G.maxDegree χ lam
    let outPMF := (samplerBalanceProtocol G δ lam hδ hΔ).run (fun v => (x₀ v, true))
    1 - (Fintype.card V : ℝ) ^ (-lam) ≤
      (outPMF.toOuterMeasure
        {out : V → Option (Fin χ) |
          ∃ hfull : ∀ v, (out v).isSome,
            IsAdditivelyBalanced G B (partialToTotal out hfull) ∧
              ∀ i : Fin χ,
                max 0 (idealFreq (Fintype.card V) χ - B) ≤
                    (colorFreq (partialToTotal out hfull) i : ℝ) ∧
                  (colorFreq (partialToTotal out hfull) i : ℝ) ≤
                    idealFreq (Fintype.card V) χ + B}).toReal := by
  classical
  intro χ B outPMF
  have hn2 : 2 ≤ Fintype.card V := card_verts_ge_two_of_maxDegree_pos G hΔ
  have hχ_pos : 0 < χ := samplerChi_pos G hδ hΔ
  have hχ_ge : (2 + δ) * (G.maxDegree : ℝ) ≤ (χ : ℝ) := mul_maxDegree_le_samplerChi G δ
  have h2Δ : 2 * G.maxDegree < χ := by
    have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hΔ
    have : (2 * G.maxDegree : ℝ) < (χ : ℝ) := by nlinarith
    exact_mod_cast this
  have hγpos : 0 < samplerGamma G.maxDegree χ := samplerGamma_pos hδ hΔ hχ_ge
  have hσpos : 0 < idealFreq (Fintype.card V) χ := idealFreq_pos (by omega) hχ_pos
  have hRsamp0 : 0 ≤ samplerRsamp (Fintype.card V) χ lam := by
    rw [samplerRsamp]
    have h1 : 0 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
    have h2 : 0 ≤ Real.log (2 * (χ : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ_pos
      linarith)
    nlinarith
  set r : ℝ := samplerRsamp (Fintype.card V) χ lam / samplerGamma G.maxDegree χ
  have hr0 : 0 ≤ r := div_nonneg hRsamp0 hγpos.le
  have hB_eq : B = Real.sqrt (8 * idealFreq (Fintype.card V) χ * r) + 2 * r := by
    dsimp only [B, samplerB, r]
    congr 1
    · congr 1; ring
    · ring
  have hB0 : 0 ≤ B := by rw [hB_eq]; positivity
  -- Verify upper and lower tail exponents at `t = B` are both `≥ R_samp`.
  have hup : ∀ i : Fin χ,
      ((uniformProperColoring G χ (maxDegree_lt_samplerChi G hδ hΔ)).toOuterMeasure
        {x | idealFreq (Fintype.card V) χ + B ≤ (colorFreq x i : ℝ)}).toReal ≤
        Real.exp (-samplerRsamp (Fintype.card V) χ lam) := by
    intro i
    refine (uniform_color_frequency_upper G h2Δ i hB0).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hBsq : 2 * r * (idealFreq (Fintype.card V) χ + B) ≤ B ^ 2 := by
      have hsq : (Real.sqrt (8 * idealFreq (Fintype.card V) χ * r)) ^ 2 =
          8 * idealFreq (Fintype.card V) χ * r := Real.sq_sqrt (by positivity)
      have hcalc : B ^ 2 - 2 * r * (idealFreq (Fintype.card V) χ + B) =
          6 * idealFreq (Fintype.card V) χ * r +
            2 * r * Real.sqrt (8 * idealFreq (Fintype.card V) χ * r) := by
        rw [hB_eq]; nlinarith [hsq]
      have hnn : 0 ≤ 6 * idealFreq (Fintype.card V) χ * r +
          2 * r * Real.sqrt (8 * idealFreq (Fintype.card V) χ * r) := by positivity
      linarith
    rw [le_div_iff₀ (by positivity : 0 < 2 * (idealFreq (Fintype.card V) χ + B))]
    have hRs_eq : samplerRsamp (Fintype.card V) χ lam = samplerGamma G.maxDegree χ * r := by
      dsimp only [r]; field_simp
    rw [hRs_eq]
    nlinarith
  have hlo : ∀ i : Fin χ,
      ((uniformProperColoring G χ (maxDegree_lt_samplerChi G hδ hΔ)).toOuterMeasure
        {x | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - B}).toReal ≤
        Real.exp (-samplerRsamp (Fintype.card V) χ lam) := by
    intro i
    refine (uniform_color_frequency_lower G h2Δ i hB0).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hBsq : 8 * idealFreq (Fintype.card V) χ * r ≤ B ^ 2 := by
      have hsq : (Real.sqrt (8 * idealFreq (Fintype.card V) χ * r)) ^ 2 =
          8 * idealFreq (Fintype.card V) χ * r := Real.sq_sqrt (by positivity)
      have hge : Real.sqrt (8 * idealFreq (Fintype.card V) χ * r) ≤ B := by
        rw [hB_eq]; linarith
      calc 8 * idealFreq (Fintype.card V) χ * r
          = (Real.sqrt (8 * idealFreq (Fintype.card V) χ * r)) ^ 2 := hsq.symm
        _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    rw [le_div_iff₀ (by positivity : 0 < 8 * idealFreq (Fintype.card V) χ)]
    have hRs_eq : samplerRsamp (Fintype.card V) χ lam = samplerGamma G.maxDegree χ * r := by
      dsimp only [r]; field_simp
    rw [hRs_eq]
    nlinarith
  have hmain := sampler_balance_of_tail_bound G hδ hlam hΔ hup hlo x₀
  refine hmain.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top outPMF _)
    (outPMF.toOuterMeasure.mono ?_))
  rintro out ⟨hfull, hbal⟩
  exact ⟨hfull, hbal, fun i => hbal.mem_range i⟩

/-- **Theorem 3.3, part (a), asymptotic form (Eq. `eq:sampler-asymptotic-bound`)**:
For every fixed `δ > 0`, there is an explicit constant `K_δ > 0` depending only on `δ` such that
for every graph `G` with `Δ ≥ 1` and every `λ ≥ 1`,
`B_χ ≤ K_δ * (√((λ + 1) σ_χ lg n) + (λ + 1) lg n)`. -/
theorem sampler_balance_asymptotic_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ},
        1 ≤ lam → 1 ≤ G.maxDegree →
        samplerB (Fintype.card V) G.maxDegree (samplerChi G δ) lam ≤
          K * (Real.sqrt ((lam + 1) * idealFreq (Fintype.card V) (samplerChi G δ) *
              lg (Fintype.card V : ℝ)) +
            (lam + 1) * lg (Fintype.card V : ℝ)) := by
  set C_R : ℝ := (7 / 2 + Real.log (6 + 2 * δ) / Real.log 2) * Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6 : 0 < Real.log (6 + 2 * δ) := Real.log_pos (by linarith)
  have hCR_pos : 0 < C_R := by positivity
  set fac : ℝ := C_R * ((1 + δ) / δ)
  have hfac_pos : 0 < fac := by positivity
  refine ⟨max (Real.sqrt (8 * fac)) (2 * fac), lt_max_of_lt_right (by positivity), ?_⟩
  intro V _ G _ lam hlam hΔ
  set n := Fintype.card V
  set χ := samplerChi G δ
  have hn2 : 2 ≤ n := card_verts_ge_two_of_maxDegree_pos G hΔ
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
  have hlg_ge : 1 ≤ lg (n : ℝ) := one_le_lg_of_two_le hn2
  have hlg_eq : Real.log (n : ℝ) = Real.log 2 * lg (n : ℝ) := by
    rw [lg_eq_log_div, mul_div_cancel₀ _ hlog2.ne']
  have hχ_ge : (2 + δ) * (G.maxDegree : ℝ) ≤ (χ : ℝ) := mul_maxDegree_le_samplerChi G δ
  have hΔ_le_n : (G.maxDegree : ℝ) ≤ (n : ℝ) := by
    have : G.maxDegree ≤ n := by
      have hne : Nonempty V := nonempty_of_maxDegree_pos G hΔ
      obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      rw [hv]
      exact (G.degree_lt_card_verts v).le
    exact_mod_cast this
  have h2χ_le : 2 * (χ : ℝ) ≤ (6 + 2 * δ) * (n : ℝ) := by
    have hceil : (χ : ℝ) < (2 + δ) * (G.maxDegree : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hlog2χ : Real.log (2 * (χ : ℝ)) ≤
      (1 + Real.log (6 + 2 * δ) / Real.log 2) * Real.log (n : ℝ) := by
    have hχpos : 0 < χ := samplerChi_pos G hδ hΔ
    calc Real.log (2 * (χ : ℝ))
        ≤ Real.log ((6 + 2 * δ) * (n : ℝ)) := Real.log_le_log (by positivity) h2χ_le
      _ = Real.log (6 + 2 * δ) + Real.log (n : ℝ) :=
          Real.log_mul (by linarith) (by linarith)
      _ ≤ (Real.log (6 + 2 * δ) / Real.log 2) * Real.log (n : ℝ) + Real.log (n : ℝ) := by
          have h1 : Real.log (6 + 2 * δ) ≤
              (Real.log (6 + 2 * δ) / Real.log 2) * Real.log (n : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
            nlinarith
          linarith
      _ = (1 + Real.log (6 + 2 * δ) / Real.log 2) * Real.log (n : ℝ) := by ring
  have hRsamp_le : samplerRsamp n χ lam ≤ C_R * ((lam + 1) * lg (n : ℝ)) := by
    rw [samplerRsamp]
    have hlam4 : lam + 4 ≤ (5 / 2) * (lam + 1) := by linarith
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := by linarith
    have hlam1 : (1 : ℝ) ≤ lam + 1 := by linarith
    have hc0 : 0 ≤ 1 + Real.log (6 + 2 * δ) / Real.log 2 := by positivity
    have hterm_a : (lam + 4) * Real.log (n : ℝ) ≤ (5 / 2) * (lam + 1) * Real.log (n : ℝ) := by
      nlinarith
    have hterm_b : Real.log (2 * (χ : ℝ)) ≤
        (1 + Real.log (6 + 2 * δ) / Real.log 2) * (lam + 1) * Real.log (n : ℝ) := by
      calc Real.log (2 * (χ : ℝ))
          ≤ (1 + Real.log (6 + 2 * δ) / Real.log 2) * Real.log (n : ℝ) := hlog2χ
        _ ≤ (1 + Real.log (6 + 2 * δ) / Real.log 2) * ((lam + 1) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hc0
        _ = (1 + Real.log (6 + 2 * δ) / Real.log 2) * (lam + 1) * Real.log (n : ℝ) := by ring
    calc (lam + 4) * Real.log (n : ℝ) + Real.log (2 * (χ : ℝ))
        ≤ (5 / 2) * (lam + 1) * Real.log (n : ℝ) +
            (1 + Real.log (6 + 2 * δ) / Real.log 2) * (lam + 1) * Real.log (n : ℝ) :=
          add_le_add hterm_a hterm_b
      _ = C_R * ((lam + 1) * lg (n : ℝ)) := by dsimp only [C_R]; rw [hlg_eq]; ring
  have hγ_ge : δ / (1 + δ) ≤ samplerGamma G.maxDegree χ := samplerGamma_ge hδ hΔ hχ_ge
  have hγ_pos : 0 < samplerGamma G.maxDegree χ := samplerGamma_pos hδ hΔ hχ_ge
  have hinv_γ : (samplerGamma G.maxDegree χ)⁻¹ ≤ (1 + δ) / δ := by
    calc (samplerGamma G.maxDegree χ)⁻¹
        ≤ (δ / (1 + δ))⁻¹ := inv_anti₀ (by positivity) hγ_ge
      _ = (1 + δ) / δ := inv_div _ _
  have hr_le : samplerRsamp n χ lam / samplerGamma G.maxDegree χ ≤
      fac * ((lam + 1) * lg (n : ℝ)) := by
    rw [div_eq_mul_inv]
    have hRs0 : 0 ≤ samplerRsamp n χ lam := by
      rw [samplerRsamp]
      have hχ1 : (1 : ℝ) ≤ 2 * (χ : ℝ) := by
        have : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast samplerChi_pos G hδ hΔ
        linarith
      have := Real.log_nonneg hχ1
      nlinarith
    calc samplerRsamp n χ lam * (samplerGamma G.maxDegree χ)⁻¹
        ≤ (C_R * ((lam + 1) * lg (n : ℝ))) * ((1 + δ) / δ) :=
          mul_le_mul hRsamp_le hinv_γ (inv_nonneg.mpr hγ_pos.le) (by positivity)
      _ = fac * ((lam + 1) * lg (n : ℝ)) := by dsimp only [fac]; ring
  rw [samplerB]
  set K := max (Real.sqrt (8 * fac)) (2 * fac)
  have hK1 : Real.sqrt (8 * fac) ≤ K := le_max_left _ _
  have hK2 : 2 * fac ≤ K := le_max_right _ _
  have hterm1 : Real.sqrt (8 * idealFreq n χ * samplerRsamp n χ lam / samplerGamma G.maxDegree χ) ≤
      K * Real.sqrt ((lam + 1) * idealFreq n χ * lg (n : ℝ)) := by
    have harg : 8 * idealFreq n χ * samplerRsamp n χ lam / samplerGamma G.maxDegree χ ≤
        (8 * fac) * ((lam + 1) * idealFreq n χ * lg (n : ℝ)) := by
      have hσ0 := idealFreq_nonneg n χ
      calc 8 * idealFreq n χ * samplerRsamp n χ lam / samplerGamma G.maxDegree χ
          = 8 * idealFreq n χ * (samplerRsamp n χ lam / samplerGamma G.maxDegree χ) := by ring
        _ ≤ 8 * idealFreq n χ * (fac * ((lam + 1) * lg (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = (8 * fac) * ((lam + 1) * idealFreq n χ * lg (n : ℝ)) := by ring
    calc Real.sqrt (8 * idealFreq n χ * samplerRsamp n χ lam / samplerGamma G.maxDegree χ)
        ≤ Real.sqrt ((8 * fac) * ((lam + 1) * idealFreq n χ * lg (n : ℝ))) := Real.sqrt_le_sqrt harg
      _ = Real.sqrt (8 * fac) * Real.sqrt ((lam + 1) * idealFreq n χ * lg (n : ℝ)) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ K * Real.sqrt ((lam + 1) * idealFreq n χ * lg (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hK1 (Real.sqrt_nonneg _)
  have hterm2 : 2 * samplerRsamp n χ lam / samplerGamma G.maxDegree χ ≤
      K * ((lam + 1) * lg (n : ℝ)) := by
    calc 2 * samplerRsamp n χ lam / samplerGamma G.maxDegree χ
        = 2 * (samplerRsamp n χ lam / samplerGamma G.maxDegree χ) := by ring
      _ ≤ 2 * (fac * ((lam + 1) * lg (n : ℝ))) := mul_le_mul_of_nonneg_left hr_le (by norm_num)
      _ = (2 * fac) * ((lam + 1) * lg (n : ℝ)) := by ring
      _ ≤ K * ((lam + 1) * lg (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hK2 (by positivity)
  linarith

/-- **Theorem 3.3, part (b) (`thm:sampler-balance`, Eq. `eq:sampler-load`)**:
For `δ > 0`, `λ ≥ 1`, `Δ ≥ 1`, and `0 < η ≤ 1`, if the load condition
`σ_χ ≥ 8 R_samp / (γ η²)` (Eq. `eq:sampler-load`) holds, then Algorithm 1 outputs, with
probability at least `1 - n^{-λ}`, no local failure and a proper `η`-relatively balanced
`χ`-coloring. -/
theorem sampler_balance_relative {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ lam η : ℝ} (hδ : 0 < δ) (hlam : 1 ≤ lam)
    (hΔ : 1 ≤ G.maxDegree) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hload : 8 * samplerRsamp (Fintype.card V) (samplerChi G δ) lam /
        (samplerGamma G.maxDegree (samplerChi G δ) * η ^ 2) ≤
      idealFreq (Fintype.card V) (samplerChi G δ))
    (x₀ : V → Fin (samplerChi G δ)) :
    let χ := samplerChi G δ
    let outPMF := (samplerBalanceProtocol G δ lam hδ hΔ).run (fun v => (x₀ v, true))
    1 - (Fintype.card V : ℝ) ^ (-lam) ≤
      (outPMF.toOuterMeasure
        {out : V → Option (Fin χ) |
          ∃ hfull : ∀ v, (out v).isSome,
            IsRelativelyBalanced G η (partialToTotal out hfull)}).toReal := by
  classical
  intro χ outPMF
  have hn2 : 2 ≤ Fintype.card V := card_verts_ge_two_of_maxDegree_pos G hΔ
  have hχ_pos : 0 < χ := samplerChi_pos G hδ hΔ
  have hχ_ge : (2 + δ) * (G.maxDegree : ℝ) ≤ (χ : ℝ) := mul_maxDegree_le_samplerChi G δ
  have h2Δ : 2 * G.maxDegree < χ := by
    have hΔpos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hΔ
    have : (2 * G.maxDegree : ℝ) < (χ : ℝ) := by nlinarith
    exact_mod_cast this
  have hγpos : 0 < samplerGamma G.maxDegree χ := samplerGamma_pos hδ hΔ hχ_ge
  have hσpos : 0 < idealFreq (Fintype.card V) χ := idealFreq_pos (by omega) hχ_pos
  set t : ℝ := η * idealFreq (Fintype.card V) χ
  have ht0 : 0 ≤ t := by positivity
  have hload_mul : 8 * samplerRsamp (Fintype.card V) χ lam ≤
      samplerGamma G.maxDegree χ * η ^ 2 * idealFreq (Fintype.card V) χ := by
    have h1 := (div_le_iff₀ (by positivity : 0 < samplerGamma G.maxDegree χ * η ^ 2)).mp hload
    linarith
  have hup : ∀ i : Fin χ,
      ((uniformProperColoring G χ (maxDegree_lt_samplerChi G hδ hΔ)).toOuterMeasure
        {x | idealFreq (Fintype.card V) χ + t ≤ (colorFreq x i : ℝ)}).toReal ≤
        Real.exp (-samplerRsamp (Fintype.card V) χ lam) := by
    intro i
    refine (uniform_color_frequency_upper G h2Δ i ht0).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [le_div_iff₀ (by positivity : 0 < 2 * (idealFreq (Fintype.card V) χ + t))]
    have h2 : 2 * (idealFreq (Fintype.card V) χ + t) ≤ 4 * idealFreq (Fintype.card V) χ := by
      dsimp only [t]; nlinarith
    have hRs0 : 0 ≤ samplerRsamp (Fintype.card V) χ lam := by
      rw [samplerRsamp]
      have h1 : 0 ≤ Real.log (Fintype.card V : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
      have h2' : 0 ≤ Real.log (2 * (χ : ℝ)) := by
        have hχ1 : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ_pos
        exact Real.log_nonneg (by linarith)
      nlinarith
    have hstep1 : samplerRsamp (Fintype.card V) χ lam * (2 * (idealFreq (Fintype.card V) χ + t)) ≤
        4 * samplerRsamp (Fintype.card V) χ lam * idealFreq (Fintype.card V) χ := by
      nlinarith
    have hstep2 : 4 * samplerRsamp (Fintype.card V) χ lam * idealFreq (Fintype.card V) χ ≤
        samplerGamma G.maxDegree χ * t ^ 2 := by
      have ht_sq : samplerGamma G.maxDegree χ * t ^ 2 =
          (samplerGamma G.maxDegree χ * η ^ 2 * idealFreq (Fintype.card V) χ) *
            idealFreq (Fintype.card V) χ := by dsimp only [t]; ring
      rw [ht_sq]
      nlinarith
    linarith
  have hlo : ∀ i : Fin χ,
      ((uniformProperColoring G χ (maxDegree_lt_samplerChi G hδ hΔ)).toOuterMeasure
        {x | (colorFreq x i : ℝ) ≤ idealFreq (Fintype.card V) χ - t}).toReal ≤
        Real.exp (-samplerRsamp (Fintype.card V) χ lam) := by
    intro i
    refine (uniform_color_frequency_lower G h2Δ i ht0).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [le_div_iff₀ (by positivity : 0 < 8 * idealFreq (Fintype.card V) χ)]
    have ht_sq : samplerGamma G.maxDegree χ * t ^ 2 =
        (samplerGamma G.maxDegree χ * η ^ 2 * idealFreq (Fintype.card V) χ) *
          idealFreq (Fintype.card V) χ := by dsimp only [t]; ring
    rw [ht_sq]
    nlinarith
  have hmain := sampler_balance_of_tail_bound G hδ hlam hΔ hup hlo x₀
  refine hmain.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top outPMF _)
    (outPMF.toOuterMeasure.mono ?_))
  rintro out ⟨hfull, hbal⟩
  exact ⟨hfull, isRelativelyBalanced_iff_additivelyBalanced.mpr hbal⟩

/-- **Theorem 3.3, complexity bounds (`thm:sampler-balance`)**:
For every fixed `δ > 0`, there exist explicit constants `C_round, C_bw > 0` depending only on `δ`
such that for every graph `G` with `Δ ≥ 1` and every `λ ≥ 1`:
1. `samplerBalanceProtocol` uses at most `C_round * (λ + 1) * lg n` `CONGEST` rounds (independent
   of the graph diameter `D`),
2. every edge message uses at most `C_bw * lg n` bits, and
3. a sequential simulation scanning `m` edges and `n` vertices per round takes at most
   `C_round * ((m + n) * (λ + 1) * lg n)` total operations. -/
theorem sampler_balance_congest_complexity {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_round C_bw : ℝ, 0 < C_round ∧ 0 < C_bw ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ},
        1 ≤ lam → ∀ (hΔ : 1 ≤ G.maxDegree),
        let proto := samplerBalanceProtocol G δ lam hδ hΔ
        (proto.rounds : ℝ) ≤ C_round * ((lam + 1) * lg (Fintype.card V : ℝ)) ∧
        proto.HasBandwidthLe (2 * Nat.clog 2 (samplerChi G δ) + 1) ∧
        ((2 * Nat.clog 2 (samplerChi G δ) + 1 : ℕ) : ℝ) ≤ C_bw * lg (Fintype.card V : ℝ) ∧
        (((edgeCount G + Fintype.card V) * proto.rounds : ℕ) : ℝ) ≤
          C_round * (((edgeCount G : ℝ) + (Fintype.card V : ℝ)) *
            ((lam + 1) * lg (Fintype.card V : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCδ : 0 < samplerConst δ := samplerConst_pos hδ
  set C_round : ℝ := 3 * samplerConst δ * Real.log 2 + 1
  set C_bw : ℝ := 2 * (1 + lg (3 + δ)) + 3
  have hlg3δ : 0 < lg (3 + δ) := by
    rw [lg_eq_log_div]
    exact div_pos (Real.log_pos (by linarith)) hlog2
  refine ⟨C_round, C_bw, by positivity, by positivity, ?_⟩
  intro V _ G _ lam hlam hΔ proto
  have hn2 : 2 ≤ Fintype.card V := card_verts_ge_two_of_maxDegree_pos G hΔ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hlg_ge : 1 ≤ lg (Fintype.card V : ℝ) := one_le_lg_of_two_le hn2
  have hlog_eq : Real.log (Fintype.card V : ℝ) = Real.log 2 * lg (Fintype.card V : ℝ) := by
    rw [lg_eq_log_div, mul_div_cancel₀ _ hlog2.ne']
  have hrounds : (proto.rounds : ℝ) ≤ C_round * ((lam + 1) * lg (Fintype.card V : ℝ)) := by
    have hlog_zeta : Real.log (Fintype.card V : ℝ) +
        Real.log (1 / samplerZeta (Fintype.card V) lam) =
        (lam + 5) * Real.log (Fintype.card V : ℝ) := by
      rw [samplerZeta, one_div, Real.log_inv, Real.log_rpow hn_pos]
      ring
    have hceil : (samplerRounds (Fintype.card V) δ lam : ℝ) ≤
        samplerConst δ * (Real.log (Fintype.card V : ℝ) +
          Real.log (1 / samplerZeta (Fintype.card V) lam)) + 1 := by
      have harg_nn : 0 ≤ samplerConst δ * (Real.log (Fintype.card V : ℝ) +
          Real.log (1 / samplerZeta (Fintype.card V) lam)) := by
        rw [hlog_zeta]
        have hln0 : 0 ≤ Real.log (Fintype.card V : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
        positivity
      exact (Nat.ceil_lt_add_one harg_nn).le
    have hproto_r : (proto.rounds : ℝ) = (samplerRounds (Fintype.card V) δ lam : ℝ) + 1 := by
      dsimp only [proto, samplerBalanceProtocol]
      push_cast
      rfl
    have hlam5 : lam + 5 ≤ 3 * (lam + 1) := by linarith
    have h2le : (2 : ℝ) ≤ (lam + 1) * lg (Fintype.card V : ℝ) := by nlinarith
    rw [hproto_r]
    calc (samplerRounds (Fintype.card V) δ lam : ℝ) + 1
        ≤ samplerConst δ * ((lam + 5) * (Real.log 2 * lg (Fintype.card V : ℝ))) + 2 := by
          rw [hlog_zeta, hlog_eq] at hceil; linarith
      _ ≤ samplerConst δ * (3 * (lam + 1) * (Real.log 2 * lg (Fintype.card V : ℝ))) +
            (lam + 1) * lg (Fintype.card V : ℝ) := by
          have hfac : 0 ≤ samplerConst δ * (Real.log 2 * lg (Fintype.card V : ℝ)) := by positivity
          nlinarith
      _ = C_round * ((lam + 1) * lg (Fintype.card V : ℝ)) := by dsimp only [C_round]; ring
  have hbw_bits : ((2 * Nat.clog 2 (samplerChi G δ) + 1 : ℕ) : ℝ) ≤
      C_bw * lg (Fintype.card V : ℝ) := by
    have hχ_pos : 1 ≤ samplerChi G δ := samplerChi_pos G hδ hΔ
    have hclog := nat_clog_two_le_logb_add_one hχ_pos
    have hΔ_le_n : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) := by
      have : G.maxDegree ≤ Fintype.card V := by
        have hne : Nonempty V := nonempty_of_maxDegree_pos G hΔ
        obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
        rw [hv]
        exact (G.degree_lt_card_verts v).le
      exact_mod_cast this
    have hχ_le : (samplerChi G δ : ℝ) ≤ (3 + δ) * (Fintype.card V : ℝ) := by
      have hceil : (samplerChi G δ : ℝ) < (2 + δ) * (G.maxDegree : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Fintype.card V)
      nlinarith
    have hlgχ : lg (samplerChi G δ : ℝ) ≤ lg (3 + δ) + lg (Fintype.card V : ℝ) := by
      rw [lg_eq_log_div, lg_eq_log_div, lg_eq_log_div]
      have hlog_le : Real.log (samplerChi G δ : ℝ) ≤
          Real.log (3 + δ) + Real.log (Fintype.card V : ℝ) := by
        rw [← Real.log_mul (by linarith) hn_pos.ne']
        exact Real.log_le_log (by positivity) hχ_le
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_le hlog2.le
    push_cast
    calc 2 * (Nat.clog 2 (samplerChi G δ) : ℝ) + 1
        ≤ 2 * (lg (samplerChi G δ : ℝ) + 1) + 1 := by linarith
      _ ≤ 2 * (lg (3 + δ) + lg (Fintype.card V : ℝ) + 1) + 1 := by linarith
      _ = 2 * lg (Fintype.card V : ℝ) + (2 * lg (3 + δ) + 3) := by ring
      _ ≤ 2 * lg (Fintype.card V : ℝ) + (2 * lg (3 + δ) + 3) * lg (Fintype.card V : ℝ) := by
          nlinarith
      _ = C_bw * lg (Fintype.card V : ℝ) := by dsimp only [C_bw]; ring
  refine ⟨hrounds, samplerBalanceProtocol_hasBandwidthLe G hδ hΔ, hbw_bits, ?_⟩
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hrounds
    (show (0 : ℝ) ≤ (edgeCount G : ℝ) + (Fintype.card V : ℝ) by positivity)
  linarith

/-- **Theorem A (Section 1.3)**:
For every fixed `δ > 0`, there exist constants `K_δ, C_round, C_bw > 0` depending only on `δ`
such that for every finite graph `G` with `Δ ≥ 1`, every `λ ≥ 1`, and any initial coloring
`x₀ : V → Fin ⌈(2 + δ) Δ⌉`:
1. `samplerBalanceProtocol` runs in at most `C_round * (λ + 1) * lg n` `CONGEST` rounds
   (independent of diameter `D`) with at most `C_bw * lg n` bits per edge message; and
2. with probability at least `1 - n^{-λ}`, no vertex declares failure and the output is a proper
   coloring with `χ = ⌈(2 + δ) Δ⌉` colors satisfying
   `|f(i) - n / χ| ≤ K_δ * (√((λ + 1) (n / χ) lg n) + (λ + 1) lg n)` simultaneously for all `i`. -/
theorem thmA_sampler_balance {δ : ℝ} (hδ : 0 < δ) :
    ∃ K C_round C_bw : ℝ, 0 < K ∧ 0 < C_round ∧ 0 < C_bw ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {lam : ℝ}, 1 ≤ lam → ∀ (hΔ : 1 ≤ G.maxDegree) (x₀ : V → Fin (samplerChi G δ)),
        let χ := samplerChi G δ
        let proto := samplerBalanceProtocol G δ lam hδ hΔ
        let F := K * (Real.sqrt ((lam + 1) * idealFreq (Fintype.card V) χ *
            lg (Fintype.card V : ℝ)) + (lam + 1) * lg (Fintype.card V : ℝ))
        (proto.rounds : ℝ) ≤ C_round * ((lam + 1) * lg (Fintype.card V : ℝ)) ∧
        proto.HasBandwidthLe (2 * Nat.clog 2 χ + 1) ∧
        ((2 * Nat.clog 2 χ + 1 : ℕ) : ℝ) ≤ C_bw * lg (Fintype.card V : ℝ) ∧
        1 - (Fintype.card V : ℝ) ^ (-lam) ≤
          ((proto.run (fun v => (x₀ v, true))).toOuterMeasure
            {out : V → Option (Fin χ) |
              ∃ hfull : ∀ v, (out v).isSome,
                IsAdditivelyBalanced G F (partialToTotal out hfull)}).toReal := by
  obtain ⟨K, hK, hBasymp⟩ := sampler_balance_asymptotic_bound hδ
  obtain ⟨C_round, C_bw, hCr, hCbw, hcomp⟩ := sampler_balance_congest_complexity hδ
  refine ⟨K, C_round, C_bw, hK, hCr, hCbw, ?_⟩
  intro V _ G _ lam hlam hΔ x₀ χ proto F
  obtain ⟨hrounds, hbw, hbw_lg, _⟩ := hcomp G hlam hΔ
  refine ⟨hrounds, hbw, hbw_lg, ?_⟩
  have hB_le : samplerB (Fintype.card V) G.maxDegree χ lam ≤ F := hBasymp G hlam hΔ
  have hexpl := sampler_balance_explicit G hδ hlam hΔ x₀
  refine hexpl.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((proto.run (fun v => (x₀ v, true))).toOuterMeasure.mono ?_))
  rintro out ⟨hfull, hbal, _⟩
  obtain ⟨hprop, hdev⟩ := isAdditivelyBalanced_iff.mp hbal
  exact ⟨hfull, isAdditivelyBalanced_iff.mpr ⟨hprop, fun i => (hdev i).trans hB_le⟩⟩

end Papers.arxiv_2608_02920
