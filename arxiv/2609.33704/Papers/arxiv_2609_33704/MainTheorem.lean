module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, "Non-Adaptive Learning of Sparse
   Erdős--Rényi Graphs via Affine Splitting", arXiv:2609.33704 (v1),
   https://arxiv.org/abs/2609.33704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33704.FalsePositives
public import Papers.arxiv_2609_33704.GlobalWorkload
public import Papers.arxiv_2609_33704.TypicalGraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Main Recovery, Query Complexity, and Decoding-Time Guarantees (`arXiv:2609.33704v1`)

This module combines the typical-graph concentration bounds, deterministic edge preservation,
false-positive elimination, global candidate-workload tail bounds, and general-`n` power-of-two
padding coupling to prove the main algorithmic guarantees of Hoang Ta, *Non-Adaptive Learning of
Sparse Erdős--Rényi Graphs via Affine Splitting* (`arXiv:2609.33704v1`), under standard Lean axioms:

1. **Joint finite-size failure bounds on `Fin (2 ^ m)`**: explicit upper bounds
   `prob_joint_not_exactRecovery_pow_two_le` and `prob_joint_decoderOps_pow_two_gt_le` over the
   product law `G(Fin (2 ^ m), q) × designTraceMeasure`.
2. **Power-of-two asymptotic main theorem**: `thm_main_pow_two` establishing `O(kbar * m)`
   non-adaptive queries, exact edge-set recovery with probability `1 - o(1)`, and `O(kbar * m)`
   decoding operations with probability `1 - o(1)` throughout `kbar → ∞` and
   `kbar = o((2 ^ m) ^ 2)`.
3. **General-`n` main theorem**: `thm_main` (and existential-constant corollary
   `thm_main_exists_const`) on `G(Fin n, q n) × generalDesignMeasure n (q n)` establishing
   `O(kbar * log₂ n)` non-adaptive queries, exact recovery with probability `1 - o(1)`, and
   `O(kbar * log₂ n)` decoding operations with probability `1 - o(1)` throughout `kbar → ∞` and
   `kbar = o(n ^ 2)`.
4. **Slowly growing logarithmic sparsity witness**: `logarithmic_regime_recovery_witness`
   instantiating `thm_main` on the concrete sequence `q n = log₂ n / C(n, 2)` (`n ≥ 4`), where
   `kbar n = log₂ n → ∞` and `kbar n = o(n ^ 2)`.

## Main declarations

- `Papers.arxiv_2609_33704.powTwoDecoderOpsConst`, `Papers.arxiv_2609_33704.decoderOpsConst`
- `Papers.arxiv_2609_33704.prob_joint_not_exactRecovery_pow_two_le`,
  `Papers.arxiv_2609_33704.prob_joint_decoderOps_pow_two_gt_le`
- `Papers.arxiv_2609_33704.thm_main_pow_two`
- `Papers.arxiv_2609_33704.thm_main`, `Papers.arxiv_2609_33704.thm_main_exists_const`
- `Papers.arxiv_2609_33704.logarithmicSparsityProb`,
  `Papers.arxiv_2609_33704.logarithmic_regime_recovery_witness`

## Source correspondence

Corresponds to `main.tex`, Sections 2.1, 4, and 4.3:
- `\label{thm:main}`, `\label{sec:main}`: `prob_joint_not_exactRecovery_pow_two_le`,
  `prob_joint_decoderOps_pow_two_gt_le`, `thm_main_pow_two`, `thm_main`,
  `thm_main_exists_const`.
- `\label{eq:regime}`, `\label{sec:contributions}`: `logarithmicSparsityProb`,
  `logarithmic_regime_recovery_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped BigOperators ENNReal Finset ProbabilityTheory SimpleGraph unitInterval

namespace Papers.arxiv_2609_33704

/-! ### Explicit Operation-Count Constants and Product-Measure Conditioning Helper -/

/-- Explicit word-RAM operation-count constant `1851` for power-of-two vertex counts `2 ^ m`. -/
def powTwoDecoderOpsConst : ℝ := 1851

/-- Definitional unfolding of `powTwoDecoderOpsConst`. -/
theorem powTwoDecoderOpsConst_def : powTwoDecoderOpsConst = 1851 := by rfl

/-- Positivity of `powTwoDecoderOpsConst`. -/
theorem powTwoDecoderOpsConst_pos : 0 < powTwoDecoderOpsConst := by
  rw [powTwoDecoderOpsConst_def]; norm_num

/-- Explicit word-RAM operation-count constant `15520` for general vertex counts `n`. -/
def decoderOpsConst : ℝ := 15520

/-- Definitional unfolding of `decoderOpsConst`. -/
theorem decoderOpsConst_def : decoderOpsConst = 15520 := by rfl

/-- Positivity of `decoderOpsConst`. -/
theorem decoderOpsConst_pos : 0 < decoderOpsConst := by
  rw [decoderOpsConst_def]; norm_num

private lemma prod_measureReal_le_add_of_section_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) {T : Set α} (hT : MeasurableSet T)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsec : ∀ x ∈ T, ν.real {y | (x, y) ∈ E} ≤ δ) :
    (μ.prod ν).real E ≤ μ.real Tᶜ + δ := by
  have hsub : E ⊆ (Tᶜ ×ˢ (Set.univ : Set β)) ∪ (E ∩ (T ×ˢ (Set.univ : Set β))) := by
    rintro ⟨x, y⟩ hxy
    by_cases hx : x ∈ T
    · exact Or.inr ⟨hxy, hx, trivial⟩
    · exact Or.inl ⟨hx, trivial⟩
  have hunion : (μ.prod ν).real E ≤
      (μ.prod ν).real (Tᶜ ×ˢ (Set.univ : Set β)) +
        (μ.prod ν).real (E ∩ (T ×ˢ (Set.univ : Set β))) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hfirst : (μ.prod ν).real (Tᶜ ×ˢ (Set.univ : Set β)) = μ.real Tᶜ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  have hmeas_inter : MeasurableSet (E ∩ (T ×ˢ (Set.univ : Set β))) :=
    hE.inter (hT.prod MeasurableSet.univ)
  have hsecond_enn : (μ.prod ν) (E ∩ (T ×ˢ (Set.univ : Set β))) ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply hmeas_inter]
    calc ∫⁻ x, ν (Prod.mk x ⁻¹' (E ∩ (T ×ˢ (Set.univ : Set β)))) ∂μ
        ≤ ∫⁻ _x, ENNReal.ofReal δ ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ T
          · have hpre : Prod.mk x ⁻¹' (E ∩ (T ×ˢ (Set.univ : Set β))) = {y | (x, y) ∈ E} := by
              ext y; simp [hx]
            rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
            exact ENNReal.ofReal_le_ofReal (hsec x hx)
          · have hpre : Prod.mk x ⁻¹' (E ∩ (T ×ˢ (Set.univ : Set β))) = ∅ := by
              ext y; simp [hx]
            rw [hpre, measure_empty]
            exact zero_le
      _ = ENNReal.ofReal δ := by rw [lintegral_const, measure_univ, mul_one]
  have hsecond : (μ.prod ν).real (E ∩ (T ×ˢ (Set.univ : Set β))) ≤ δ := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hδ]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hsecond_enn
  linarith

/-! ### Explicit Finite-Size Joint Failure Bounds on `Fin (2 ^ m)` -/

/-- Explicit finite-`m` upper bound on the joint exact-recovery failure probability over
`G(Fin (2 ^ m), q) × designTraceMeasure`. -/
theorem prob_joint_not_exactRecovery_pow_two_le {m : ℕ} {q kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ))
    (hk : 1 < kbar)
    (hm4 : 4 ≤ m)
    (hkm : 2 * √kbar < (2 ^ m : ℝ))
    (hp : p = designPrime kbar) :
    ((G(Fin (2 ^ m), ⟨q, hq⟩)).prod (designTraceMeasure m kbar p)).real
        {x | by classical exact decoderOutput m kbar p x.1 x.2 ≠ x.1.edgeFinset} ≤
      (2 * Real.exp (-kbar ^ (1 / 3 : ℝ) / 3) +
        (Real.exp 1 / 3) ^ (3 * √kbar) +
        4 * √kbar * (Real.exp 1 / 8) ^ (24 * √kbar) +
        (1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ)))) +
      ((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24) := by
  let T : Set (SimpleGraph (Fin (2 ^ m))) := {G | IsTypicalGraph m q (typicalEps kbar) G}
  have hstep := prod_measureReal_le_add_of_section_le
    (μ := G(Fin (2 ^ m), ⟨q, hq⟩)) (ν := designTraceMeasure m kbar p)
    (E := {x | by classical exact decoderOutput m kbar p x.1 x.2 ≠ x.1.edgeFinset})
    (T := T) (δ := ((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24))
    (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet (by positivity)
    (fun G hG ↦ prob_decoderOutput_ne_edgeFinset_le hG (typicalEps_le_one kbar) hkbar hk hkm hp)
  have htyp :
      (G(Fin (2 ^ m), ⟨q, hq⟩)).real Tᶜ ≤
        2 * Real.exp (-kbar ^ (1 / 3 : ℝ) / 3) +
          (Real.exp 1 / 3) ^ (3 * √kbar) +
          4 * √kbar * (Real.exp 1 / 8) ^ (24 * √kbar) +
          (1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ))) := by
    have hcompl : Tᶜ = {G : SimpleGraph (Fin (2 ^ m)) | ¬ IsTypicalGraph m q (typicalEps kbar) G} :=
      rfl
    have hk_q : 1 ≤ q * ((2 ^ m : ℕ).choose 2 : ℝ) := hkbar ▸ hk.le
    have hkm_q : 2 * √(q * ((2 ^ m : ℕ).choose 2 : ℝ)) < (2 ^ m : ℝ) := hkbar ▸ hkm
    rw [hcompl, hkbar]
    exact prob_not_isTypicalGraph_le m q hq hk_q hm4 hkm_q
  exact hstep.trans (add_le_add htyp le_rfl)

/-- Explicit finite-`m` upper bound on the joint probability that `decoderOps` exceeds
`powTwoDecoderOpsConst * kbar * m` over `G(Fin (2 ^ m), q) × designTraceMeasure`. -/
theorem prob_joint_decoderOps_pow_two_gt_le {m : ℕ} {q kbar : ℝ} {p : ℕ} [Fact (Nat.Prime p)]
    (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hkbar : kbar = q * ((2 ^ m : ℕ).choose 2 : ℝ))
    (hk : 1 ≤ kbar)
    (hm4 : 4 ≤ m)
    (hkm : 2 * √kbar < (2 ^ m : ℝ))
    (hp : p = designPrime kbar) :
    ((G(Fin (2 ^ m), ⟨q, hq⟩)).prod (designTraceMeasure m kbar p)).real
        {x | powTwoDecoderOpsConst * kbar * (m : ℝ) < (decoderOps m kbar p x.1 x.2 : ℝ)} ≤
      (2 * Real.exp (-kbar ^ (1 / 3 : ℝ) / 3) +
        (Real.exp 1 / 3) ^ (3 * √kbar) +
        4 * √kbar * (Real.exp 1 / 8) ^ (24 * √kbar) +
        (1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ)))) +
      workloadConstC4 * (1 / (kbar * (m : ℝ)) + 1 / (p : ℝ) +
        (totalStages m kbar : ℝ) / ((p : ℝ) * kbar ^ 2 * (m : ℝ) ^ 2)) := by
  let T : Set (SimpleGraph (Fin (2 ^ m))) := {G | IsTypicalGraph m q (typicalEps kbar) G}
  have hm_exp : baseBlockExp kbar ≤ m := le_of_lt (baseBlockExp_lt_of_two_mul_sqrt_lt hk hkm)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hM_le : (totalStages m kbar : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast totalStages_le_two_mul m kbar
  have hδ_nn : 0 ≤ workloadConstC4 * (1 / (kbar * (m : ℝ)) + 1 / (p : ℝ) +
      (totalStages m kbar : ℝ) / ((p : ℝ) * kbar ^ 2 * (m : ℝ) ^ 2)) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) :=
      Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
    have hc4 : 0 < workloadConstC4 := workloadConstC4_pos
    positivity
  have hsec : ∀ G ∈ T,
      (designTraceMeasure m kbar p).real
        {ω | powTwoDecoderOpsConst * kbar * (m : ℝ) < (decoderOps m kbar p G ω : ℝ)} ≤
      workloadConstC4 * (1 / (kbar * (m : ℝ)) + 1 / (p : ℝ) +
        (totalStages m kbar : ℝ) / ((p : ℝ) * kbar ^ 2 * (m : ℝ) ^ 2)) := by
    intro G hG
    have hsub :
        {ω | powTwoDecoderOpsConst * kbar * (m : ℝ) < (decoderOps m kbar p G ω : ℝ)} ⊆
          {ω | workloadConstC3 * kbar * (m : ℝ) < (totalWorkload m kbar p G ω : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hops : (decoderOps m kbar p G ω : ℝ) ≤
          21 * (totalWorkload m kbar p G ω : ℝ) + (totalStages m kbar : ℝ) + 1 := by
        exact_mod_cast decoderOps_le m kbar p G ω
      rw [powTwoDecoderOpsConst_def] at hω
      rw [workloadConstC3_def]
      have hkm1 : 1 ≤ kbar * (m : ℝ) := by nlinarith
      have hm_km : (m : ℝ) ≤ kbar * (m : ℝ) := by nlinarith
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (prob_totalWorkload_gt_le hG (typicalEps_le_one kbar) hkbar hk hm_exp hp)
  have hstep := prod_measureReal_le_add_of_section_le
    (μ := G(Fin (2 ^ m), ⟨q, hq⟩)) (ν := designTraceMeasure m kbar p)
    (E := {x | powTwoDecoderOpsConst * kbar * (m : ℝ) < (decoderOps m kbar p x.1 x.2 : ℝ)})
    (T := T) (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet hδ_nn hsec
  have htyp :
      (G(Fin (2 ^ m), ⟨q, hq⟩)).real Tᶜ ≤
        2 * Real.exp (-kbar ^ (1 / 3 : ℝ) / 3) +
          (Real.exp 1 / 3) ^ (3 * √kbar) +
          4 * √kbar * (Real.exp 1 / 8) ^ (24 * √kbar) +
          (1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ))) := by
    have hcompl : Tᶜ = {G : SimpleGraph (Fin (2 ^ m)) | ¬ IsTypicalGraph m q (typicalEps kbar) G} :=
      rfl
    have hk_q : 1 ≤ q * ((2 ^ m : ℕ).choose 2 : ℝ) := hkbar ▸ hk
    have hkm_q : 2 * √(q * ((2 ^ m : ℕ).choose 2 : ℝ)) < (2 ^ m : ℝ) := hkbar ▸ hkm
    rw [hcompl, hkbar]
    exact prob_not_isTypicalGraph_le m q hq hk_q hm4 hkm_q
  exact hstep.trans (add_le_add htyp le_rfl)

/-! ### Asymptotic Decay Helper along Divergent Parameter Sequences -/

private lemma tendsto_typicality_rhs_zero {ι : Type*} {l : Filter ι}
    {k : ι → ℝ} {m : ι → ℕ}
    (hk_top : Filter.Tendsto k l Filter.atTop)
    (hm_top : Filter.Tendsto m l Filter.atTop) :
    Filter.Tendsto
      (fun i ↦ 2 * Real.exp (-(k i) ^ (1 / 3 : ℝ) / 3) +
        (Real.exp 1 / 3) ^ (3 * √(k i)) +
        4 * √(k i) * (Real.exp 1 / 8) ^ (24 * √(k i)) +
        (1 / √(m i : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m i : ℝ))))
      l (nhds 0) := by
  have hsqrt_k : Filter.Tendsto (fun i ↦ √(k i)) l Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hk_top).congr
      fun i ↦ (Real.sqrt_eq_rpow (k i)).symm
  have ht1 : Filter.Tendsto (fun i ↦ 2 * Real.exp (-(k i) ^ (1 / 3 : ℝ) / 3)) l (nhds 0) := by
    have hpow : Filter.Tendsto (fun i ↦ (k i) ^ (1 / 3 : ℝ)) l Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hk_top
    have harg : Filter.Tendsto (fun i ↦ -(k i) ^ (1 / 3 : ℝ) / 3) l Filter.atBot := by
      have heq : (fun i ↦ -(k i) ^ (1 / 3 : ℝ) / 3) =
          fun i ↦ (-(1 / 3 : ℝ)) * (k i) ^ (1 / 3 : ℝ) := by ext i; ring
      rw [heq]
      exact Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hpow
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp harg)
  have ht2 : Filter.Tendsto (fun i ↦ (Real.exp 1 / 3) ^ (3 * √(k i))) l (nhds 0) := by
    have hr0 : (-1 : ℝ) < Real.exp 1 / 3 := by linarith [Real.exp_pos 1]
    have he3_lt : Real.exp 1 / 3 < 1 := by linarith [Real.exp_one_lt_three]
    exact (tendsto_rpow_atTop_of_base_lt_one (Real.exp 1 / 3) hr0 he3_lt).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) hsqrt_k)
  have ht3 : Filter.Tendsto (fun i ↦ 4 * √(k i) * (Real.exp 1 / 8) ^ (24 * √(k i)))
      l (nhds 0) := by
    set r : ℝ := Real.exp 1 / 8
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_lt : r < 1 := by dsimp [r]; linarith [Real.exp_one_lt_three]
    set c : ℝ := -24 * Real.log r
    have hc_pos : 0 < c := by
      dsimp [c]
      have hlog : Real.log r < 0 := Real.log_neg hr_pos hr_lt
      linarith
    have hlim : Filter.Tendsto (fun x : ℝ ↦ 4 * (x ^ (1 : ℝ) * Real.exp (-c * x)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc_pos)
    have hlim' : Filter.Tendsto (fun x : ℝ ↦ 4 * x * r ^ (24 * x)) Filter.atTop (nhds 0) := by
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x _
      rw [Real.rpow_one]
      have hexp : Real.exp (-c * x) = r ^ (24 * x) := by
        rw [Real.rpow_def_of_pos hr_pos]; congr 1; dsimp [c]; ring
      rw [hexp]; ring
    exact hlim'.comp hsqrt_k
  have hsqrt_m : Filter.Tendsto (fun i ↦ √(m i : ℝ)) l Filter.atTop :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).comp hm_top).congr
      fun i ↦ (Real.sqrt_eq_rpow (m i : ℝ)).symm
  have ht4 : Filter.Tendsto (fun i ↦ 1 / √(m i : ℝ)) l (nhds 0) :=
    hsqrt_m.inv_tendsto_atTop.congr fun _ ↦ (one_div _).symm
  have ht5 : Filter.Tendsto (fun i ↦ Real.exp (-(3 / 5 : ℝ) * √(m i : ℝ))) l (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hsqrt_m)
  simpa using ((ht1.add ht2).add ht3).add (ht4.add ht5)

private lemma tendsto_workload_rhs_zero {ι : Type*} {l : Filter ι}
    {k : ι → ℝ} {m : ι → ℕ}
    (hk_top : Filter.Tendsto k l Filter.atTop)
    (hm_top : Filter.Tendsto m l Filter.atTop) :
    Filter.Tendsto
      (fun i ↦ workloadConstC4 *
        (1 / (k i * (m i : ℝ)) + 1 / (designPrime (k i) : ℝ) +
          (totalStages (m i) (k i) : ℝ) /
            ((designPrime (k i) : ℝ) * (k i) ^ 2 * (m i : ℝ) ^ 2)))
      l (nhds 0) := by
  have hk_inv_zero : Filter.Tendsto (fun i ↦ 1 / k i) l (nhds 0) :=
    hk_top.inv_tendsto_atTop.congr fun _ ↦ (one_div _).symm
  have hsqrt_k : Filter.Tendsto (fun i ↦ √(k i)) l Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hk_top).congr
      fun i ↦ (Real.sqrt_eq_rpow (k i)).symm
  have hp_top : Filter.Tendsto (fun i ↦ (designPrime (k i) : ℝ)) l Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun i ↦ ?_)
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2000) hsqrt_k)
    have hge := designPrime_ge (k i)
    have hc : (C1Const : ℝ) = 2000 := rfl
    rwa [hc] at hge
  have hp_inv_zero : Filter.Tendsto (fun i ↦ 1 / (designPrime (k i) : ℝ)) l (nhds 0) :=
    hp_top.inv_tendsto_atTop.congr fun _ ↦ (one_div _).symm
  have hmaj_zero : Filter.Tendsto
      (fun i ↦ workloadConstC4 * (1 / k i + 1 / (designPrime (k i) : ℝ) + 2 * (1 / k i)))
      l (nhds 0) := by
    have h1 := (hk_inv_zero.add hp_inv_zero).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hk_inv_zero)
    simpa using (tendsto_const_nhds (x := workloadConstC4)).mul h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_zero ?_ ?_
  · filter_upwards [hk_top.eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with i hki hmi
    have hk0 : 0 < k i := by linarith
    have hm0 : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr hmi
    have hp0 : (0 : ℝ) < (designPrime (k i) : ℝ) :=
      Nat.cast_pos.mpr (designPrime_prime (k i)).pos
    have hc4 : 0 < workloadConstC4 := workloadConstC4_pos
    positivity
  · filter_upwards [hk_top.eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with i hki hmi
    have hm_real : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hmi
    have hp1 : (1 : ℝ) ≤ (designPrime (k i) : ℝ) := by
      exact_mod_cast (designPrime_prime (k i)).one_le
    have hM_le : (totalStages (m i) (k i) : ℝ) ≤ 2 * (m i : ℝ) := by
      exact_mod_cast totalStages_le_two_mul (m i) (k i)
    have hb1 : 1 / (k i * (m i : ℝ)) ≤ 1 / k i :=
      one_div_le_one_div_of_le (by linarith) (by nlinarith)
    have hb3 : (totalStages (m i) (k i) : ℝ) /
        ((designPrime (k i) : ℝ) * (k i) ^ 2 * (m i : ℝ) ^ 2) ≤ 2 * (1 / k i) := by
      have hden_pos : 0 < (designPrime (k i) : ℝ) * (k i) ^ 2 * (m i : ℝ) ^ 2 := by positivity
      have hk_pos : 0 < k i := by linarith
      rw [show 2 * (1 / k i) = 2 / k i by ring, div_le_div_iff₀ hden_pos hk_pos]
      have hkm_le : (totalStages (m i) (k i) : ℝ) * k i ≤ 2 * (m i : ℝ) * k i :=
        mul_le_mul_of_nonneg_right hM_le hk_pos.le
      have hkm_sq : k i * (m i : ℝ) ≤ (k i) ^ 2 * (m i : ℝ) ^ 2 :=
        mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
      nlinarith
    exact mul_le_mul_of_nonneg_left (by linarith) workloadConstC4_pos.le

/-! ### Main Theorem for Power-of-Two Vertex Counts `Fin (2 ^ m)` -/

/-- **Main theorem on `Fin (2 ^ m)`**: if `kbar m = q m * C(2 ^ m, 2)` satisfies `kbar m → ∞` and
`kbar m = o((2 ^ m) ^ 2)`, then as `m → ∞`:
(i) the non-adaptive query batch `queryBatch` has cardinality
`Fintype.card (QueryIndex m (kbar m) (p m)) = queryCount m (kbar m) = O(kbar m * m)`;
(ii) the outcome-driven decoder `decoderOutputFromOutcomes` (inspecting `G` solely via those
`queryCount m (kbar m)` pre-selected `edgeQueryFinset` outcomes) recovers `G.edgeFinset` exactly
with joint probability tending to `1`;
(iii) the outcome-driven operation count `decoderOpsFromOutcomes` is at most
`powTwoDecoderOpsConst * kbar m * m` with joint probability tending to `1`. -/
theorem thm_main_pow_two (q : ℕ → ℝ)
    (hq : ∀ m, q m ∈ Set.Icc (0 : ℝ) 1)
    (hk_top : Filter.Tendsto (fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ))
      Filter.atTop Filter.atTop)
    (hk_littleO : Asymptotics.IsLittleO Filter.atTop
      (fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)) (fun m ↦ ((2 ^ m : ℕ) : ℝ) ^ 2)) :
    let kbar : ℕ → ℝ := fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)
    let p : ℕ → ℕ := fun m ↦ designPrime (kbar m)
    ((∀ m, Fintype.card (QueryIndex m (kbar m) (p m)) = queryCount m (kbar m)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun m ↦ (queryCount m (kbar m) : ℝ)) (fun m ↦ kbar m * (m : ℝ))) ∧
    Filter.Tendsto
      (fun m ↦ ((G(Fin (2 ^ m), ⟨q m, hq m⟩)).prod (designTraceMeasure m (kbar m) (p m))).real
        {x | by classical
          exact decoderOutputFromOutcomes m (kbar m) (p m) x.2
            (fun idx ↦ edgeQueryFinset x.1 (queryBatch m (kbar m) (p m) x.2 idx)) =
              x.1.edgeFinset})
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun m ↦ ((G(Fin (2 ^ m), ⟨q m, hq m⟩)).prod (designTraceMeasure m (kbar m) (p m))).real
        {x | (decoderOpsFromOutcomes m (kbar m) (p m) x.2
          (fun idx ↦ edgeQueryFinset x.1 (queryBatch m (kbar m) (p m) x.2 idx)) : ℝ) ≤
            powTwoDecoderOpsConst * kbar m * (m : ℝ)})
      Filter.atTop (nhds 1) := by
  dsimp only
  set kbar : ℕ → ℝ := fun m ↦ q m * ((2 ^ m : ℕ).choose 2 : ℝ)
  set p : ℕ → ℕ := fun m ↦ designPrime (kbar m)
  have hev_o : ∀ᶠ m in Filter.atTop, ‖kbar m‖ ≤ (1 / 8 : ℝ) * ‖((2 ^ m : ℕ) : ℝ) ^ 2‖ :=
    Asymptotics.isLittleO_iff.mp hk_littleO (by norm_num)
  have hev_2sqrt : ∀ᶠ m in Filter.atTop, 2 * √(kbar m) < (2 ^ m : ℝ) := by
    filter_upwards [hk_top.eventually_ge_atTop 1, hev_o] with m hkm hm_o
    have hk_nn : 0 ≤ kbar m := by linarith
    rw [Real.norm_of_nonneg hk_nn, Real.norm_of_nonneg (sq_nonneg _)] at hm_o
    have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have h4k_lt : 4 * kbar m < (2 ^ m : ℝ) ^ 2 := by
      have hm_o' : kbar m ≤ (1 / 8 : ℝ) * (2 ^ m : ℝ) ^ 2 := by simpa using hm_o
      linarith [sq_pos_of_pos hpow_pos]
    have hsqrt_lt := Real.sqrt_lt_sqrt (by positivity) h4k_lt
    have hlhs : √(4 * kbar m) = 2 * √(kbar m) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rwa [hlhs, Real.sqrt_sq hpow_pos.le] at hsqrt_lt
  refine ⟨⟨fun m ↦ card_queryIndex m (kbar m), ?_⟩, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 32008008 ?_
    filter_upwards [hk_top.eventually_ge_atTop (1 : ℝ), hev_2sqrt] with m hkm h2sqrt
    have hm_exp : baseBlockExp (kbar m) ≤ m :=
      le_of_lt (baseBlockExp_lt_of_two_mul_sqrt_lt hkm h2sqrt)
    have hq_le := (queryCount_le hkm hm_exp).2
    have hkm_nn : 0 ≤ kbar m * (m : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hkm_nn]
    linarith
  · simp_rw [← decoderOutput_eq_fromOutcomes]
    have hcomp_eq : ∀ m,
        ({x : SimpleGraph (Fin (2 ^ m)) × DesignTrace m (kbar m) (p m) |
          by classical exact decoderOutput m (kbar m) (p m) x.1 x.2 = x.1.edgeFinset})ᶜ =
        {x | by classical exact decoderOutput m (kbar m) (p m) x.1 x.2 ≠ x.1.edgeFinset} :=
      fun _ ↦ rfl
    have hfail : Filter.Tendsto
        (fun m ↦ ((G(Fin (2 ^ m), ⟨q m, hq m⟩)).prod (designTraceMeasure m (kbar m) (p m))).real
          ({x | by classical exact decoderOutput m (kbar m) (p m) x.1 x.2 = x.1.edgeFinset})ᶜ)
        Filter.atTop (nhds 0) := by
      have hrhs : Filter.Tendsto
          (fun m ↦ (2 * Real.exp (-(kbar m) ^ (1 / 3 : ℝ) / 3) +
            (Real.exp 1 / 3) ^ (3 * √(kbar m)) +
            4 * √(kbar m) * (Real.exp 1 / 8) ^ (24 * √(kbar m)) +
            (1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ)))) +
            ((2 ^ m : ℝ)) ^ (2 - Real.logb 2 24))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_typicality_rhs_zero hk_top Filter.tendsto_id).add
          tendsto_pow_two_sub_logb_24_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hk_top.eventually_gt_atTop (1 : ℝ), Filter.eventually_ge_atTop 4, hev_2sqrt]
        with m hk1 hm4 h2sqrt
      rw [hcomp_eq m]
      exact prob_joint_not_exactRecovery_pow_two_le (hq m) rfl hk1 hm4 h2sqrt rfl
    have heq_fn :
        (fun m ↦ ((G(Fin (2 ^ m), ⟨q m, hq m⟩)).prod (designTraceMeasure m (kbar m) (p m))).real
          {x | by classical exact decoderOutput m (kbar m) (p m) x.1 x.2 = x.1.edgeFinset}) =
        fun m ↦ 1 - ((G(Fin (2 ^ m), ⟨q m, hq m⟩)).prod (designTraceMeasure m (kbar m) (p m))).real
          ({x | by classical exact decoderOutput m (kbar m) (p m) x.1 x.2 = x.1.edgeFinset})ᶜ := by
      ext m
      rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
      ring
    rw [heq_fn]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
  · simp_rw [← decoderOps_eq_fromOutcomes]
    have hfail : Filter.Tendsto
        (fun m ↦ ((G(Fin (2 ^ m), ⟨q m, hq m⟩)).prod (designTraceMeasure m (kbar m) (p m))).real
          ({x | (decoderOps m (kbar m) (p m) x.1 x.2 : ℝ) ≤
            powTwoDecoderOpsConst * kbar m * (m : ℝ)})ᶜ)
        Filter.atTop (nhds 0) := by
      have hrhs : Filter.Tendsto
          (fun m ↦ (2 * Real.exp (-(kbar m) ^ (1 / 3 : ℝ) / 3) +
            (Real.exp 1 / 3) ^ (3 * √(kbar m)) +
            4 * √(kbar m) * (Real.exp 1 / 8) ^ (24 * √(kbar m)) +
            (1 / √(m : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m : ℝ)))) +
            workloadConstC4 * (1 / (kbar m * (m : ℝ)) + 1 / (designPrime (kbar m) : ℝ) +
              (totalStages m (kbar m) : ℝ) /
                ((designPrime (kbar m) : ℝ) * (kbar m) ^ 2 * (m : ℝ) ^ 2)))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_typicality_rhs_zero hk_top Filter.tendsto_id).add
          (tendsto_workload_rhs_zero hk_top Filter.tendsto_id)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hk_top.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop 4, hev_2sqrt]
        with m hk1 hm4 h2sqrt
      have hcomp_m :
          ({x : SimpleGraph (Fin (2 ^ m)) × DesignTrace m (kbar m) (p m) |
            (decoderOps m (kbar m) (p m) x.1 x.2 : ℝ) ≤
              powTwoDecoderOpsConst * kbar m * (m : ℝ)})ᶜ =
          {x | powTwoDecoderOpsConst * kbar m * (m : ℝ) <
            (decoderOps m (kbar m) (p m) x.1 x.2 : ℝ)} := by
        ext x; simp
      rw [hcomp_m]
      exact prob_joint_decoderOps_pow_two_gt_le (hq m) rfl hk1 hm4 h2sqrt rfl
    have heq_fn :
        (fun m ↦ ((G(Fin (2 ^ m), ⟨q m, hq m⟩)).prod (designTraceMeasure m (kbar m) (p m))).real
          {x | (decoderOps m (kbar m) (p m) x.1 x.2 : ℝ) ≤
            powTwoDecoderOpsConst * kbar m * (m : ℝ)}) =
        fun m ↦ 1 - ((G(Fin (2 ^ m), ⟨q m, hq m⟩)).prod (designTraceMeasure m (kbar m) (p m))).real
          ({x | (decoderOps m (kbar m) (p m) x.1 x.2 : ℝ) ≤
            powTwoDecoderOpsConst * kbar m * (m : ℝ)})ᶜ := by
      ext m
      rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
      ring
    rw [heq_fn]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail

/-! ### Main Theorem for General Vertex Counts `Fin n` -/

private lemma tendsto_paddedExp_atTop :
    Filter.Tendsto paddedExp Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ b, fun n hn ↦ ?_⟩
  have h1 : b = Nat.clog 2 (2 ^ b) := (Nat.clog_pow 2 b one_lt_two).symm
  change b ≤ Nat.clog 2 n
  rw [h1]
  exact Nat.clog_mono_right 2 hn

/-- **Main theorem (`arXiv:2609.33704v1`, Theorem 1)**: let `G ~ G(Fin n, q n)` where
`kbar n = q n * C(n, 2)` satisfies `kbar n → ∞` and `kbar n = o(n ^ 2)`. Under the non-adaptive
affine query design `generalQueryBatch` and outcome-driven binary splitting decoder
`generalDecoderOutputFromOutcomes` (`C₁ = 2000`, `R = ⌈log₂ n⌉`):
(i) the non-adaptive query batch indexed by `GeneralQueryIndex n (q n)` has cardinality
`generalQueryCount n (q n) = O(kbar n * log₂ n)`;
(ii) the outcome-driven decoder (observing `G` solely through the `generalQueryCount n (q n)`
pre-selected `edgeQueryFinset` outcomes) recovers `G.edgeFinset` exactly with joint probability
`1 - o(1)`;
(iii) the outcome-driven word-RAM operation count `generalDecoderOpsFromOutcomes` is at most
`decoderOpsConst * kbar n * log₂ n` with joint probability `1 - o(1)`. -/
theorem thm_main (q : ℕ → ℝ)
    (hq : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1)
    (hk_top : Filter.Tendsto (fun n ↦ q n * (n.choose 2 : ℝ)) Filter.atTop Filter.atTop)
    (hk_littleO : Asymptotics.IsLittleO Filter.atTop
      (fun n ↦ q n * (n.choose 2 : ℝ)) (fun n ↦ (n : ℝ) ^ 2)) :
    let kbar : ℕ → ℝ := fun n ↦ q n * (n.choose 2 : ℝ)
    ((∀ n, Fintype.card (GeneralQueryIndex n (q n)) = generalQueryCount n (q n)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n ↦ (generalQueryCount n (q n) : ℝ))
        (fun n ↦ kbar n * Real.logb 2 (n : ℝ))) ∧
    Filter.Tendsto
      (fun n ↦ ((G(Fin n, ⟨q n, hq n⟩)).prod (generalDesignMeasure n (q n))).real
        {x | by classical
          exact generalDecoderOutputFromOutcomes n (q n) x.2
            (fun idx ↦ edgeQueryFinset x.1 (generalQueryBatch n (q n) x.2 idx)) =
              x.1.edgeFinset})
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun n ↦ ((G(Fin n, ⟨q n, hq n⟩)).prod (generalDesignMeasure n (q n))).real
        {x | (generalDecoderOpsFromOutcomes n (q n) x.2
          (fun idx ↦ edgeQueryFinset x.1 (generalQueryBatch n (q n) x.2 idx)) : ℝ) ≤
            decoderOpsConst * kbar n * Real.logb 2 (n : ℝ)})
      Filter.atTop (nhds 1) := by
  dsimp only
  set kbar : ℕ → ℝ := fun n ↦ q n * (n.choose 2 : ℝ)
  set m' : ℕ → ℕ := paddedExp
  set kbar' : ℕ → ℝ := fun n ↦ paddedKbar n (q n)
  set p' : ℕ → ℕ := fun n ↦ generalDesignPrime n (q n)
  have hk'_ge : ∀ n, kbar n ≤ kbar' n := fun n ↦ (paddedKbar_bounds (hq n).1).1
  have hk'_le : ∀ n, kbar' n ≤ 4 * kbar n := fun n ↦ (paddedKbar_bounds (hq n).1).2
  have hk'_top : Filter.Tendsto kbar' Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hk'_ge hk_top
  have hm'_top : Filter.Tendsto m' Filter.atTop Filter.atTop := tendsto_paddedExp_atTop
  have hev_o : ∀ᶠ n in Filter.atTop, ‖kbar n‖ ≤ (1 / 32 : ℝ) * ‖(n : ℝ) ^ 2‖ :=
    Asymptotics.isLittleO_iff.mp hk_littleO (by norm_num)
  have hev_2sqrt' : ∀ᶠ n in Filter.atTop, 2 * √(kbar' n) < (2 ^ (m' n) : ℝ) := by
    filter_upwards [hk_top.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop 2, hev_o]
      with n hkn hn2 hn_o
    have hk_nn : 0 ≤ kbar n := by linarith
    rw [Real.norm_of_nonneg hk_nn, Real.norm_of_nonneg (sq_nonneg _)] at hn_o
    have hn_le_N : (n : ℝ) ≤ (2 ^ (m' n) : ℝ) := by exact_mod_cast le_paddedSize n
    have hsq_le : (n : ℝ) ^ 2 ≤ (2 ^ (m' n) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_N 2
    have hpow_pos : (0 : ℝ) < (2 ^ (m' n) : ℝ) := by positivity
    have hk'_nn : 0 ≤ kbar' n := hk_nn.trans (hk'_ge n)
    have h4k'_lt : 4 * kbar' n < (2 ^ (m' n) : ℝ) ^ 2 := by
      have hb : kbar' n ≤ 4 * kbar n := hk'_le n
      linarith [sq_pos_of_pos hpow_pos]
    have hsqrt_lt := Real.sqrt_lt_sqrt (by linarith) h4k'_lt
    have hlhs : √(4 * kbar' n) = 2 * √(kbar' n) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rwa [hlhs, Real.sqrt_sq hpow_pos.le] at hsqrt_lt
  refine ⟨⟨fun n ↦ card_generalQueryIndex n (q n), ?_⟩, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 256064064 ?_
    filter_upwards [Filter.eventually_ge_atTop 2, hk_top.eventually_ge_atTop (1 : ℝ), hev_2sqrt']
      with n hn2 hkn h2sqrt'
    have hk'1 : 1 ≤ kbar' n := hkn.trans (hk'_ge n)
    have hm'_exp : baseBlockExp (kbar' n) ≤ m' n :=
      le_of_lt (baseBlockExp_lt_of_two_mul_sqrt_lt hk'1 h2sqrt')
    have hq_le := (generalQueryCount_le hn2 hkn hm'_exp).2
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
    have hprod_nn : 0 ≤ kbar n * Real.logb 2 (n : ℝ) := mul_nonneg (by linarith) hlog_nn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hprod_nn]
    linarith
  · simp_rw [← generalDecoderOutput_eq_fromOutcomes]
    have hfail : Filter.Tendsto
        (fun n ↦ ((G(Fin n, ⟨q n, hq n⟩)).prod (generalDesignMeasure n (q n))).real
          ({x | by classical exact generalDecoderOutput n (q n) x.1 x.2 = x.1.edgeFinset})ᶜ)
        Filter.atTop (nhds 0) := by
      have hrhs : Filter.Tendsto
          (fun n ↦ (2 * Real.exp (-(kbar' n) ^ (1 / 3 : ℝ) / 3) +
            (Real.exp 1 / 3) ^ (3 * √(kbar' n)) +
            4 * √(kbar' n) * (Real.exp 1 / 8) ^ (24 * √(kbar' n)) +
            (1 / √(m' n : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m' n : ℝ)))) +
            ((2 ^ (m' n) : ℝ)) ^ (2 - Real.logb 2 24))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_typicality_rhs_zero hk'_top hm'_top).add
          (tendsto_pow_two_sub_logb_24_zero.comp hm'_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hk'_top.eventually_gt_atTop (1 : ℝ), hm'_top.eventually_ge_atTop 4,
        hev_2sqrt'] with n hk'1 hm'4 h2sqrt'
      let Φ : SimpleGraph (Fin (2 ^ (m' n))) × GeneralDesignTrace n (q n) →
          SimpleGraph (Fin n) × GeneralDesignTrace n (q n) :=
        fun x ↦ (x.1.comap (Fin.castLE (le_paddedSize n)), x.2)
      let bad_n : Set (SimpleGraph (Fin n) × GeneralDesignTrace n (q n)) :=
        ({x | by classical exact generalDecoderOutput n (q n) x.1 x.2 = x.1.edgeFinset})ᶜ
      have hmp := measurePreserving_comap_prod_generalDesignMeasure n (hq n)
      rw [← hmp.measureReal_preimage (Set.toFinite bad_n).measurableSet.nullMeasurableSet]
      have hpre_sub :
          Φ ⁻¹' bad_n ⊆
            {x | by classical
              exact decoderOutput (m' n) (kbar' n) (p' n) x.1 x.2 ≠ x.1.edgeFinset} := by
        intro x hx
        simp only [Set.mem_preimage, bad_n, Set.mem_compl_iff, Set.mem_ofPred_eq, Φ] at hx ⊢
        intro hrec
        exact hx (generalDecoderOutput_eq_edgeFinset_of_comap hk'1.le h2sqrt' x.1 x.2 hrec)
      have hk'_eq : kbar' n = q n * ((2 ^ (m' n) : ℕ).choose 2 : ℝ) := paddedKbar_def n (q n)
      have hp'_eq : p' n = designPrime (kbar' n) := generalDesignPrime_def n (q n)
      have hmeas_eq : generalDesignMeasure n (q n) =
          designTraceMeasure (m' n) (kbar' n) (p' n) := generalDesignMeasure_def n (q n)
      refine (measureReal_mono hpre_sub (measure_ne_top _ _)).trans ?_
      rw [hmeas_eq]
      exact prob_joint_not_exactRecovery_pow_two_le (hq n) hk'_eq hk'1 hm'4 h2sqrt' hp'_eq
    have heq_fn :
        (fun n ↦ ((G(Fin n, ⟨q n, hq n⟩)).prod (generalDesignMeasure n (q n))).real
          {x | by classical exact generalDecoderOutput n (q n) x.1 x.2 = x.1.edgeFinset}) =
        fun n ↦ 1 - ((G(Fin n, ⟨q n, hq n⟩)).prod (generalDesignMeasure n (q n))).real
          ({x | by classical exact generalDecoderOutput n (q n) x.1 x.2 = x.1.edgeFinset})ᶜ := by
      ext n
      rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
      ring
    rw [heq_fn]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
  · simp_rw [← generalDecoderOps_eq_fromOutcomes]
    have hfail : Filter.Tendsto
        (fun n ↦ ((G(Fin n, ⟨q n, hq n⟩)).prod (generalDesignMeasure n (q n))).real
          ({x | (generalDecoderOps n (q n) x.1 x.2 : ℝ) ≤
            decoderOpsConst * kbar n * Real.logb 2 (n : ℝ)})ᶜ)
        Filter.atTop (nhds 0) := by
      have hrhs : Filter.Tendsto
          (fun n ↦ (2 * Real.exp (-(kbar' n) ^ (1 / 3 : ℝ) / 3) +
            (Real.exp 1 / 3) ^ (3 * √(kbar' n)) +
            4 * √(kbar' n) * (Real.exp 1 / 8) ^ (24 * √(kbar' n)) +
            (1 / √(m' n : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m' n : ℝ)))) +
            workloadConstC4 * (1 / (kbar' n * (m' n : ℝ)) + 1 / (designPrime (kbar' n) : ℝ) +
              (totalStages (m' n) (kbar' n) : ℝ) /
                ((designPrime (kbar' n) : ℝ) * (kbar' n) ^ 2 * (m' n : ℝ) ^ 2)))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_typicality_rhs_zero hk'_top hm'_top).add
          (tendsto_workload_rhs_zero hk'_top hm'_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [Filter.eventually_ge_atTop 2, hk_top.eventually_ge_atTop (1 : ℝ),
        hm'_top.eventually_ge_atTop 4, hev_2sqrt'] with n hn2 hkn hm'4 h2sqrt'
      have hk'1 : 1 ≤ kbar' n := hkn.trans (hk'_ge n)
      let Φ : SimpleGraph (Fin (2 ^ (m' n))) × GeneralDesignTrace n (q n) →
          SimpleGraph (Fin n) × GeneralDesignTrace n (q n) :=
        fun x ↦ (x.1.comap (Fin.castLE (le_paddedSize n)), x.2)
      let bad_ops : Set (SimpleGraph (Fin n) × GeneralDesignTrace n (q n)) :=
        ({x | (generalDecoderOps n (q n) x.1 x.2 : ℝ) ≤
          decoderOpsConst * kbar n * Real.logb 2 (n : ℝ)})ᶜ
      have hmp := measurePreserving_comap_prod_generalDesignMeasure n (hq n)
      rw [← hmp.measureReal_preimage (Set.toFinite bad_ops).measurableSet.nullMeasurableSet]
      have hpre_sub :
          Φ ⁻¹' bad_ops ⊆
            {x | workloadConstC3 * kbar' n * (m' n : ℝ) <
              (totalWorkload (m' n) (kbar' n) (p' n) x.1 x.2 : ℝ)} := by
        intro x hx
        simp only [Set.mem_preimage, bad_ops, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Φ]
          at hx ⊢
        by_contra! hw_le
        have hops_nat := generalDecoderOps_le_of_comap n (q n) x.1 x.2
        have hops_real : (generalDecoderOps n (q n) (x.1.comap (Fin.castLE (le_paddedSize n))) x.2 :
            ℝ) ≤ 22 * (totalWorkload (m' n) (kbar' n) (p' n) x.1 x.2 : ℝ) +
              (totalStages (m' n) (kbar' n) : ℝ) + 2 := by exact_mod_cast hops_nat
        have hM_le : (totalStages (m' n) (kbar' n) : ℝ) ≤ 2 * (m' n : ℝ) := by
          exact_mod_cast totalStages_le_two_mul (m' n) (kbar' n)
        have hm'1 : (1 : ℝ) ≤ (m' n : ℝ) := by exact_mod_cast (by omega : 1 ≤ m' n)
        have hkm'1 : 1 ≤ kbar' n * (m' n : ℝ) := by nlinarith
        have hm'_km' : (m' n : ℝ) ≤ kbar' n * (m' n : ℝ) := by nlinarith
        rw [workloadConstC3_def] at hw_le
        have h1940 :
            (generalDecoderOps n (q n) (x.1.comap (Fin.castLE (le_paddedSize n))) x.2 : ℝ) ≤
              1940 * (kbar' n * (m' n : ℝ)) := by linarith
        have hexp_le : (m' n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := paddedExp_le_two_mul_logb hn2
        have hk'_le_n : kbar' n ≤ 4 * kbar n := hk'_le n
        have hprod_le : kbar' n * (m' n : ℝ) ≤ (4 * kbar n) * (2 * Real.logb 2 (n : ℝ)) :=
          mul_le_mul hk'_le_n hexp_le (Nat.cast_nonneg _) (by linarith)
        rw [decoderOpsConst_def] at hx
        linarith
      have hk'_eq : kbar' n = q n * ((2 ^ (m' n) : ℕ).choose 2 : ℝ) := paddedKbar_def n (q n)
      have hp'_eq : p' n = designPrime (kbar' n) := generalDesignPrime_def n (q n)
      have hm'_exp : baseBlockExp (kbar' n) ≤ m' n :=
        le_of_lt (baseBlockExp_lt_of_two_mul_sqrt_lt hk'1 h2sqrt')
      have hδ_nn : 0 ≤ workloadConstC4 * (1 / (kbar' n * (m' n : ℝ)) + 1 / (p' n : ℝ) +
          (totalStages (m' n) (kbar' n) : ℝ) / ((p' n : ℝ) * (kbar' n) ^ 2 * (m' n : ℝ) ^ 2)) := by
        have hp_pos : (0 : ℝ) < (p' n : ℝ) :=
          Nat.cast_pos.mpr (Fact.out : Nat.Prime (p' n)).pos
        have hc4 : 0 < workloadConstC4 := workloadConstC4_pos
        positivity
      let T : Set (SimpleGraph (Fin (2 ^ (m' n)))) :=
        {G | IsTypicalGraph (m' n) (q n) (typicalEps (kbar' n)) G}
      have hmeas_eq : generalDesignMeasure n (q n) =
          designTraceMeasure (m' n) (kbar' n) (p' n) := generalDesignMeasure_def n (q n)
      refine (measureReal_mono hpre_sub (measure_ne_top _ _)).trans ?_
      rw [hmeas_eq]
      have hstep := prod_measureReal_le_add_of_section_le
        (μ := G(Fin (2 ^ (m' n)), ⟨q n, hq n⟩))
        (ν := designTraceMeasure (m' n) (kbar' n) (p' n))
        (E := {x | workloadConstC3 * kbar' n * (m' n : ℝ) <
          (totalWorkload (m' n) (kbar' n) (p' n) x.1 x.2 : ℝ)})
        (T := T) (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet hδ_nn
        (fun G hG ↦ prob_totalWorkload_gt_le hG (typicalEps_le_one (kbar' n)) hk'_eq hk'1
          hm'_exp hp'_eq)
      have htyp' :
          (G(Fin (2 ^ (m' n)), ⟨q n, hq n⟩)).real Tᶜ ≤
            2 * Real.exp (-(kbar' n) ^ (1 / 3 : ℝ) / 3) +
              (Real.exp 1 / 3) ^ (3 * √(kbar' n)) +
              4 * √(kbar' n) * (Real.exp 1 / 8) ^ (24 * √(kbar' n)) +
              (1 / √(m' n : ℝ) + Real.exp (-(3 / 5 : ℝ) * √(m' n : ℝ))) := by
        have hcompl : Tᶜ =
            {G : SimpleGraph (Fin (2 ^ (m' n))) |
              ¬ IsTypicalGraph (m' n) (q n) (typicalEps (kbar' n)) G} := rfl
        rw [hcompl, hk'_eq]
        exact prob_not_isTypicalGraph_le (m' n) (q n) (hq n)
          (hk'_eq ▸ hk'1) hm'4 (hk'_eq ▸ h2sqrt')
      have hstep' := hstep.trans (add_le_add htyp' le_rfl)
      exact hstep'.trans_eq (by rw [hp'_eq])
    have heq_fn :
        (fun n ↦ ((G(Fin n, ⟨q n, hq n⟩)).prod (generalDesignMeasure n (q n))).real
          {x | (generalDecoderOps n (q n) x.1 x.2 : ℝ) ≤
            decoderOpsConst * kbar n * Real.logb 2 (n : ℝ)}) =
        fun n ↦ 1 - ((G(Fin n, ⟨q n, hq n⟩)).prod (generalDesignMeasure n (q n))).real
          ({x | (generalDecoderOps n (q n) x.1 x.2 : ℝ) ≤
            decoderOpsConst * kbar n * Real.logb 2 (n : ℝ)})ᶜ := by
      ext n
      rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
      ring
    rw [heq_fn]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail

/-- Existential-constant decoding-time corollary of Theorem 1 matching the asymptotic big-`O`
phrasing of part (iii) on the outcome-driven decoder `generalDecoderOpsFromOutcomes`. -/
theorem thm_main_exists_const (q : ℕ → ℝ)
    (hq : ∀ n, q n ∈ Set.Icc (0 : ℝ) 1)
    (hk_top : Filter.Tendsto (fun n ↦ q n * (n.choose 2 : ℝ)) Filter.atTop Filter.atTop)
    (hk_littleO : Asymptotics.IsLittleO Filter.atTop
      (fun n ↦ q n * (n.choose 2 : ℝ)) (fun n ↦ (n : ℝ) ^ 2)) :
    ∃ C > 0, Filter.Tendsto
      (fun n ↦ ((G(Fin n, ⟨q n, hq n⟩)).prod (generalDesignMeasure n (q n))).real
        {x | (generalDecoderOpsFromOutcomes n (q n) x.2
          (fun idx ↦ edgeQueryFinset x.1 (generalQueryBatch n (q n) x.2 idx)) : ℝ) ≤
            C * (q n * (n.choose 2 : ℝ)) * Real.logb 2 (n : ℝ)})
      Filter.atTop (nhds 1) :=
  ⟨decoderOpsConst, decoderOpsConst_pos, (thm_main q hq hk_top hk_littleO).2.2⟩

/-! ### Concrete Non-Vacuity Witness: Slowly Growing Logarithmic Sparsity (`kbar n = log₂ n`) -/

/-- Edge probability sequence `q n = log₂ n / C(n, 2)` (`n ≥ 4`, `0` for `n < 4`) realizing the
slowly growing sparsity regime `kbar n = log₂ n → ∞`, `kbar n = o(n ^ 2)` highlighted in the
paper. -/
noncomputable def logarithmicSparsityProb (n : ℕ) : ℝ :=
  if n < 4 then 0 else Real.logb 2 (n : ℝ) / (n.choose 2 : ℝ)

/-- Definitional unfolding of `logarithmicSparsityProb`. -/
theorem logarithmicSparsityProb_def (n : ℕ) :
    logarithmicSparsityProb n =
      if n < 4 then 0 else Real.logb 2 (n : ℝ) / (n.choose 2 : ℝ) := by rfl

private lemma logb_two_le_natCast (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.logb_le_iff_le_rpow one_lt_two hn_pos, Real.rpow_natCast]
  exact_mod_cast (Nat.lt_pow_self one_lt_two).le

/-- Every value of `logarithmicSparsityProb n` lies in `[0, 1]`. -/
theorem logarithmicSparsityProb_mem_Icc (n : ℕ) :
    logarithmicSparsityProb n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [logarithmicSparsityProb_def]
  split_ifs with h4
  · exact ⟨le_rfl, zero_le_one⟩
  · have hn4 : 4 ≤ n := Nat.le_of_not_lt h4
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
    have hch_ge : n ≤ n.choose 2 := by
      rw [Nat.choose_two_right]
      have hmul : n * 2 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
      omega
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < n) hch_ge)
    refine ⟨div_nonneg hlog_nn hch_pos.le, (div_le_one hch_pos).mpr ?_⟩
    exact (logb_two_le_natCast n (by omega)).trans (by exact_mod_cast hch_ge)

/-- Joint non-vacuity witness instantiating `thm_main` on `logarithmicSparsityProb`, proving
`O((log₂ n) ^ 2)` non-adaptive queries, exact outcome-driven recovery with probability `1 - o(1)`,
and `≤ decoderOpsConst * (log₂ n) ^ 2` operations with probability `1 - o(1)` in the slowly growing
regime `kbar n = log₂ n` (`n ≥ 4`). -/
theorem logarithmic_regime_recovery_witness :
    let q := logarithmicSparsityProb
    (∀ n ≥ 4, q n * (n.choose 2 : ℝ) = Real.logb 2 (n : ℝ)) ∧
    (∀ n, Fintype.card (GeneralQueryIndex n (q n)) = generalQueryCount n (q n)) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n ↦ (generalQueryCount n (q n) : ℝ))
      (fun n ↦ (Real.logb 2 (n : ℝ)) ^ 2) ∧
    Filter.Tendsto
      (fun n ↦ ((G(Fin n, ⟨q n, logarithmicSparsityProb_mem_Icc n⟩)).prod
        (generalDesignMeasure n (q n))).real
          {x | (generalDecoderOutputFromOutcomes n (q n) x.2
            (fun idx ↦ edgeQueryFinset x.1 (generalQueryBatch n (q n) x.2 idx)) :
              Set (Sym2 (Fin n))) = x.1.edgeSet})
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun n ↦ ((G(Fin n, ⟨q n, logarithmicSparsityProb_mem_Icc n⟩)).prod
        (generalDesignMeasure n (q n))).real
          {x | (generalDecoderOpsFromOutcomes n (q n) x.2
            (fun idx ↦ edgeQueryFinset x.1 (generalQueryBatch n (q n) x.2 idx)) : ℝ) ≤
              decoderOpsConst * (Real.logb 2 (n : ℝ)) ^ 2})
      Filter.atTop (nhds 1) := by
  dsimp only
  let q := logarithmicSparsityProb
  let hq := logarithmicSparsityProb_mem_Icc
  let kbar : ℕ → ℝ := fun n ↦ q n * (n.choose 2 : ℝ)
  have hk_eq : ∀ n ≥ 4, kbar n = Real.logb 2 (n : ℝ) := by
    intro n hn4
    dsimp [kbar, q]
    rw [logarithmicSparsityProb_def, ite_eq_right (not_lt.mpr hn4)]
    have hch_ne : (n.choose 2 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n)).ne'
    exact div_mul_cancel₀ _ hch_ne
  have hk_top : Filter.Tendsto kbar Filter.atTop Filter.atTop := by
    have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
      (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
    refine hlog_top.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
    exact (hk_eq n hn4).symm
  have hk_littleO : Asymptotics.IsLittleO Filter.atTop kbar (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_natCast_atTop_atTop.inv_tendsto_atTop.congr fun _ ↦ (one_div _).symm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
        rw [hk_eq n hn4]
        have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
        positivity
      · filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
        rw [hk_eq n hn4]
        have hlog_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := logb_two_le_natCast n (by omega)
        calc Real.logb 2 (n : ℝ) / (n : ℝ) ^ 2
            ≤ (n : ℝ) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hlog_le (sq_nonneg _)
          _ = 1 / (n : ℝ) := by
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1 hsq0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      exact absurd hsq0 (sq_pos_of_pos hn_pos).ne'
  have hmain := thm_main q hq hk_top hk_littleO
  have hk_eq' : ∀ n ≥ 4,
      logarithmicSparsityProb n * (n.choose 2 : ℝ) = Real.logb 2 (n : ℝ) := hk_eq
  refine ⟨hk_eq', hmain.1.1, ?_, ?_, ?_⟩
  · refine hmain.1.2.congr' Filter.EventuallyEq.rfl ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
    change logarithmicSparsityProb n * (n.choose 2 : ℝ) * Real.logb 2 (n : ℝ) =
      Real.logb 2 (n : ℝ) ^ 2
    rw [hk_eq' n hn4, sq]
  · refine hmain.2.1.congr fun n ↦ ?_
    congr 1
    ext x
    classical
    simp [q, ← SimpleGraph.coe_edgeFinset]
  · refine hmain.2.2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
    congr 1
    ext x
    change ((generalDecoderOpsFromOutcomes n (logarithmicSparsityProb n) x.2
        (fun idx ↦ edgeQueryFinset x.1
          (generalQueryBatch n (logarithmicSparsityProb n) x.2 idx)) : ℝ) ≤
        decoderOpsConst * (logarithmicSparsityProb n * (n.choose 2 : ℝ)) * Real.logb 2 (n : ℝ)) ↔
      (generalDecoderOpsFromOutcomes n (logarithmicSparsityProb n) x.2
        (fun idx ↦ edgeQueryFinset x.1
          (generalQueryBatch n (logarithmicSparsityProb n) x.2 idx)) : ℝ) ≤
        decoderOpsConst * (Real.logb 2 (n : ℝ)) ^ 2
    rw [hk_eq' n hn4, sq, ← mul_assoc]

end Papers.arxiv_2609_33704

end
