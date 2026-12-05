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
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2608_19538.ChungLu
public import Papers.arxiv_2608_19538.CoreDiameter
public import Papers.arxiv_2608_19538.PowerLaw

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Core Neighbor Volume Concentration (Claim 4.1)

This module formalizes **Claim 4.1** (`\label{claim:coreroute}`,
`main.tex`, lines 771–807):

1. Exact expectation formulas for $\mathbb{E}[\mathrm{Vol}(S_{\mathrm{in}}(u))]$ and
   $\mathbb{E}[\mathrm{Vol}(S_{\mathrm{out}}(u))]$ (`expected_coreNeighbors_weightVolume`,
   `expected_nonCoreNeighbors_weightVolume`).
2. Deterministic counterexample (`claim_coreroute_not_deterministic`) and positive finite-$n$
   failure probability (`claim_coreroute_pos_fail_prob`) demonstrating that the literal
   unqualified statement (lines 771–776) requires the "with high probability" qualifier from
   line 806.
3. Full rigorous with-high-probability concentration proofs uniformly over all $u \in S_C$
   for every $\beta \in [2, 3)$, both for weight volume (`claim_coreroute_whp_weightVolume`)
   and realized graph degree volume (`claim_coreroute_whp_degreeVolume`).

## Main results

- `Papers.arxiv_2608_19538.expected_coreNeighbors_weightVolume`
- `Papers.arxiv_2608_19538.expected_nonCoreNeighbors_weightVolume`
- `Papers.arxiv_2608_19538.claim_coreroute_not_deterministic`
- `Papers.arxiv_2608_19538.claim_coreroute_pos_fail_prob`
- `Papers.arxiv_2608_19538.claim_coreroute_whp_weightVolume`
- `Papers.arxiv_2608_19538.claim_coreroute_whp_degreeVolume`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2608_19538

section ExpectationsAndCounterexample

/-- Exact expected weight volume of core neighbors $S_{\mathrm{in}}(u) = \delta(u) \cap S_C$
(`main.tex`, lines 784–787). -/
theorem expected_coreNeighbors_weightVolume {V : Type*} [Fintype V] [DecidableEq V]
    (W : ChungLuWeights V) (u : V) :
    ∫ G, incidentWeightSum G u ((weightCore W).erase u) W.weight ∂(chungLuMeasure W) =
      (W.weight u / totalWeight W) * volumePow W 2 ((weightCore W).erase u) := by
  rw [integral_chungLu_weighted_incident W u ((weightCore W).erase u)
    (Finset.notMem_erase u _) W.weight, volumePow_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [edgeProb_eq]; ring

/-- Exact expected weight volume of non-core neighbors
$S_{\mathrm{out}}(u) = \delta(u) \setminus S_C$ (`main.tex`, lines 788–791). -/
theorem expected_nonCoreNeighbors_weightVolume {V : Type*} [Fintype V] [DecidableEq V]
    (W : ChungLuWeights V) (u : V) :
    ∫ G, incidentWeightSum G u ((Finset.univ \ weightCore W).erase u) W.weight
        ∂(chungLuMeasure W) =
      (W.weight u / totalWeight W) * volumePow W 2 ((Finset.univ \ weightCore W).erase u) := by
  rw [integral_chungLu_weighted_incident W u ((Finset.univ \ weightCore W).erase u)
    (Finset.notMem_erase u _) W.weight, volumePow_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [edgeProb_eq]; ring

/-- Counterexample showing that the literal deterministic reading of **Claim 4.1**
(`\label{claim:coreroute}`, `main.tex`, lines 771–776) fails without the "with high probability"
qualifier from line 806: on the 64-vertex star graph centered at `0`, vertex `0` lies in
`degreeCore G` ($\deg(0) = 63 \ge 64^{1/\log\log 64}$) while every neighbor has degree $1$,
giving $\mathrm{Vol}_{\deg}(S_{\mathrm{in}}(0)) = 0 < \frac{3}{4}\mathrm{Vol}_{\deg}(\delta(0))$. -/
theorem claim_coreroute_not_deterministic :
    ∃ (G : SimpleGraph (Fin 64)) (_ : DecidableRel G.Adj) (u : Fin 64),
      u ∈ degreeCore G ∧
      degreeVolume G (coreNeighbors G (degreeCore G) u) <
        (3 / 4 : ℝ) * neighborDegreeVolume G u := by
  let G : SimpleGraph (Fin 64) :=
    { Adj := fun x y ↦ (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ by rcases h with ⟨hx, hne⟩ | ⟨hx, hne⟩ <;> exact hne hx⟩ }
  classical
  have hdeg0 : G.degree 0 = 63 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset 0 = Finset.univ.erase 0 := by
      ext v; simp [G, SimpleGraph.mem_neighborFinset]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hdeg_leaf : ∀ i : Fin 64, i ≠ 0 → G.degree i = 1 := fun i hi ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset i = {0} := by
      ext v; simp [G, SimpleGraph.mem_neighborFinset, hi]
    rw [hnb, Finset.card_singleton]
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog64 : (4 : ℝ) < Real.log (64 : ℝ) := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
    norm_num; linarith
  have hll64 : (6 / 5 : ℝ) < Real.log (Real.log (64 : ℝ)) := by
    have h1 : Real.log 4 < Real.log (Real.log (64 : ℝ)) := Real.log_lt_log (by norm_num) hlog64
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hgamma_lt : coreGamma 64 < 5 / 6 := by
    rw [coreGamma_eq, Nat.cast_ofNat,
      div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log (Real.log 64))]
    linarith
  have ht_le : coreThreshold 64 ≤ 63 := by
    rw [coreThreshold_eq, Nat.cast_ofNat]
    have h1 : (64 : ℝ) ^ coreGamma 64 ≤ (64 : ℝ) ^ (5 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hgamma_lt.le
    have h2 : (64 : ℝ) ^ (5 / 6 : ℝ) = 32 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have ht_gt1 : 1 < coreThreshold 64 := by
    rw [coreThreshold_eq, Nat.cast_ofNat]
    exact Real.one_lt_rpow (by norm_num) (coreGamma_pos (by norm_num))
  refine ⟨G, inferInstance, 0, ?_, ?_⟩
  · rw [mem_degreeCore, Fintype.card_fin, hdeg0]
    exact ht_le.trans (by norm_num)
  · have hcore_nb : coreNeighbors G (degreeCore G) 0 = ∅ := by
      ext v
      rw [mem_coreNeighbors, mem_degreeCore, Fintype.card_fin]
      simp only [Finset.notMem_empty, iff_false, not_and, not_le]
      intro hadj
      have hv0 : v ≠ 0 := hadj.ne.symm
      rw [hdeg_leaf v hv0, Nat.cast_one]
      exact ht_gt1
    have hvol_in : degreeVolume G (coreNeighbors G (degreeCore G) 0) = 0 := by
      rw [hcore_nb, degreeVolume_eq_sum, Finset.sum_empty]
    have hvol_all : neighborDegreeVolume G 0 = 63 := by
      rw [neighborDegreeVolume_eq, degreeVolume_eq_sum]
      have hnb : G.neighborFinset 0 = Finset.univ.erase 0 := by
        ext v; simp [G, SimpleGraph.mem_neighborFinset]
      rw [hnb]
      have hsum : ∑ v ∈ Finset.univ.erase (0 : Fin 64), (G.degree v : ℝ) =
          ∑ _v ∈ Finset.univ.erase (0 : Fin 64), (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ by
          rw [hdeg_leaf v (Finset.ne_of_mem_erase hv), Nat.cast_one]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      norm_num
    rw [hvol_in, hvol_all]
    norm_num

/-- Under `chungLuMeasure`, for any finite weight sequence having a core vertex `u` and a non-core
vertex `v` with $0 < p_{uv}$ and $p_{uw} < 1$ for all $w \in S_C \setminus \{u\}$,
the deterministic core-volume inequality fails with strictly positive probability. -/
theorem claim_coreroute_pos_fail_prob {V : Type*} [Fintype V] [DecidableEq V]
    (W : ChungLuWeights V) {u v : V} (hu : u ∈ weightCore W) (hv : v ∉ weightCore W)
    (hpuv : 0 < edgeProb W u v) (hp_core : ∀ w ∈ (weightCore W).erase u, edgeProb W u w < 1) :
    0 < (chungLuMeasure W).real
      {G : SimpleGraph V |
        incidentWeightSum G u ((weightCore W).erase u) W.weight <
          (3 / 4 : ℝ) * incidentWeightSum G u (Finset.univ.erase u) W.weight} := by
  classical
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  have hwv_pos : 0 < W.weight v := by
    by_contra hle; push Not at hle
    have h0 : W.weight v = 0 := le_antisymm hle (W.weight_nonneg v)
    rw [edgeProb_eq, h0, mul_zero, zero_div] at hpuv
    exact lt_irrefl 0 hpuv
  let e_uv : NonDiagPair V := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
  let coreEdges : Finset (NonDiagPair V) :=
    ((weightCore W).erase u).attach.image fun w ↦
      ⟨s(u, w.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase w.2).symm⟩
  let E : Finset (NonDiagPair V) := insert e_uv coreEdges
  let b : NonDiagPair V → Bool := fun e ↦ decide (e = e_uv)
  have he_not_mem : e_uv ∉ coreEdges := by
    simp only [coreEdges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    rintro ⟨w, hw, heq⟩
    have hp : s(u, w) = s(u, v) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hp with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact hv (Finset.mem_of_mem_erase hw)
    · exact huv h1
  have hsub : {G : SimpleGraph V | ∀ e ∈ E, (e.1 ∈ G.edgeSet ↔ b e = true)} ⊆
      {G : SimpleGraph V |
        incidentWeightSum G u ((weightCore W).erase u) W.weight <
          (3 / 4 : ℝ) * incidentWeightSum G u (Finset.univ.erase u) W.weight} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have hadj_uv : G.Adj u v := by
      have h1 := (hG e_uv (Finset.mem_insert_self e_uv coreEdges)).mpr (by simp [b])
      simpa [e_uv] using h1
    have hno_core : ∀ w ∈ (weightCore W).erase u, ¬ G.Adj u w := by
      intro w hw hadj
      let ew : NonDiagPair V :=
        ⟨s(u, w), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase hw).symm⟩
      have hew_mem : ew ∈ coreEdges :=
        Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
      have hew_ne : ew ≠ e_uv := fun h ↦ he_not_mem (h ▸ hew_mem)
      have h1 := (hG ew (Finset.mem_insert_of_mem hew_mem)).mp (by simpa [ew] using hadj)
      simp [b, hew_ne] at h1
    have hcore_zero := incidentWeightSum_eq_zero_of_no_adj G u ((weightCore W).erase u)
      W.weight hno_core
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have hall_ge := single_le_incidentWeightSum G u hv_mem hadj_uv (fun w _ ↦ W.weight_nonneg w)
    rw [hcore_zero]
    linarith
  have hcyl_pos : 0 < (chungLuMeasure W).real
      {G : SimpleGraph V | ∀ e ∈ E, (e.1 ∈ G.edgeSet ↔ b e = true)} := by
    rw [chungLuMeasure_real_cylinder W E b]
    refine Finset.prod_pos fun e he ↦ ?_
    rcases Finset.mem_insert.mp he with rfl | hmem
    · simp only [b, decide_true, ↓reduceIte, e_uv, edgeProbSym2_mk]
      exact hpuv
    · have hne : e ≠ e_uv := fun h ↦ he_not_mem (h ▸ hmem)
      simp only [b, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, sub_pos]
      rcases Finset.mem_image.mp hmem with ⟨⟨w, hw⟩, _, rfl⟩
      simpa using hp_core w hw
  exact hcyl_pos.trans_le (measureReal_mono hsub (measure_ne_top _ _))

end ExpectationsAndCounterexample

section WhpCoreRoute

/-- Shared w.h.p. core-volume separation theorem: for any multiplier `M > 0`, with high probability
every core vertex $u \in S_C$ simultaneously satisfies:
1. core weight volume $\mathrm{Vol}_w(S_{\mathrm{in}}(u)) \ge M \cdot \frac{n}{W} w_u t^{3-\beta}$;
2. non-core weight volume
   $\mathrm{Vol}_w(S_{\mathrm{out}}(u)) \le 4 C_Y \frac{n}{W} w_u t^{3-\beta}$;
3. realized degree bounds $\frac{1}{4} w_v \le \deg_G(v)$ on $S_C$ and
   $\deg_G(v) \le 3 w_v + 4 \log n$ on all $V$. -/
private theorem core_concentration_master {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3)
    (F : PowerLawSequenceFamily β) (R : ℝ) (hR_pos : 0 < R) :
    ∃ CY : ℝ, 0 < CY ∧
      Tendsto (fun n : ℕ ↦
        let W := F.weights (n + 1) (Nat.succ_pos n)
        let t := coreThreshold (n + 1)
        let scale := fun u : Fin (n + 1) ↦
          (((n + 1 : ℕ) : ℝ) / totalWeight W) * W.weight u * t ^ (3 - β)
        (chungLuMeasure W).real
          {G : SimpleGraph (Fin (n + 1)) |
            (∀ u ∈ weightCore W,
              R * CY * scale u ≤ incidentWeightSum G u ((weightCore W).erase u) W.weight ∧
              incidentWeightSum G u ((Finset.univ \ weightCore W).erase u) W.weight ≤
                4 * CY * scale u ∧
              (4 * Real.log ((n + 1 : ℕ) : ℝ)) * (4 * W.weight u) ≤ CY * scale u) ∧
            (∀ v ∈ weightCore W, W.weight v / 4 ≤ (vertexDegree G v : ℝ)) ∧
            (∀ v : Fin (n + 1), (vertexDegree G v : ℝ) ≤
              3 * W.weight v + 4 * Real.log ((n + 1 : ℕ) : ℝ)) ∧
            4 * Real.log ((n + 1 : ℕ) : ℝ) ≤ t})
        atTop (𝓝 1) := by
  classical
  have hβ1 : 1 < β := by linarith
  have h3β : 0 < 3 - β := sub_pos.mpr hβ3
  obtain ⟨CW, hCW_pos, hW_ev⟩ := F.totalWeight_le_mul_log hβ2
  obtain ⟨CY, hCY_pos, hY_bound⟩ := F.volumePow_two_lt_le hβ3
  refine ⟨CY, hCY_pos, ?_⟩
  let M : ℝ := R * CY
  have hM_pos : 0 < M := mul_pos hR_pos hCY_pos
  let L : ℝ := (2 * F.cUpper / F.cLower) ^ ((β - 1)⁻¹)
  have hL_ge1 : 1 ≤ L := by
    have hr : 1 ≤ 2 * F.cUpper / F.cLower := by
      rw [one_le_div F.cLower_pos]; linarith [F.cLower_le_cUpper, F.cLower_pos]
    exact Real.one_le_rpow hr (inv_nonneg.mpr (sub_nonneg.mpr hβ1.le))
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  let K : ℝ := max 1 ((8 * M / F.cLower) ^ ((3 - β)⁻¹))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hK_pow : M ≤ (F.cLower / 8) * K ^ (3 - β) := by
    have hpos : 0 < 8 * M / F.cLower := div_pos (by linarith) F.cLower_pos
    have h1 : (8 * M / F.cLower) ^ ((3 - β)⁻¹) ≤ K := le_max_right _ _
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) h1 h3β.le
    rw [← Real.rpow_mul hpos.le, inv_mul_cancel₀ h3β.ne', Real.rpow_one] at h2
    have h3 : (F.cLower / 8) * (8 * M / F.cLower) = M := by field_simp [F.cLower_pos.ne']
    nlinarith [F.cLower_pos]
  let cCnt : ℝ := (F.cLower / (32 * CW)) * K ^ (2 - β)
  have hcCnt_pos : 0 < cCnt :=
    mul_pos (div_pos F.cLower_pos (by linarith)) (Real.rpow_pos_of_pos hK_pos _)
  let err : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) *
        Real.exp (-(cCnt * ((n + 1 : ℕ) : ℝ) ^ (((3 - β) / 2) * coreGamma (n + 1)))) +
      ((n + 1 : ℕ) : ℝ) *
        Real.exp (-((1 / 16 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 * coreGamma (n + 1)))) +
      2 / ((n + 1 : ℕ) : ℝ)
  have herr : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) *
          Real.exp (-(cCnt * ((n + 1 : ℕ) : ℝ) ^ (((3 - β) / 2) * coreGamma (n + 1)))))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        ((tendsto_sq_mul_exp_neg_rpow_coreGamma hcCnt_pos (by positivity : 0 < (3 - β) / 2)).comp
          (tendsto_add_atTop_nat 1))
      filter_upwards with n
      have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    have h2 : Tendsto (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) *
          Real.exp (-((1 / 16 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 * coreGamma (n + 1)))))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        ((tendsto_sq_mul_exp_neg_rpow_coreGamma (by norm_num : (0 : ℝ) < 1 / 16) one_pos).comp
          (tendsto_add_atTop_nat 1))
      filter_upwards with n
      have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    have h3 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [err] using (h1.add h2).add h3
  refine tendsto_prob_one_of_compl_le (Eventually.of_forall fun _ ↦ probReal_le_one _) ?_ herr
  have h1_ev := (tendsto_add_atTop_nat 1).eventually hW_ev
  have hLK_pos : 0 < F.maxScale / (L * K) := div_pos F.maxScale_pos (mul_pos hL_pos hK_pos)
  have h2_ev := (tendsto_add_atTop_nat 1).eventually (eventually_coreThreshold_le_mul_sqrt hLK_pos)
  have h3_ev := ((tendsto_rpow_coreGamma_div_log_pow (by positivity : 0 < (3 - β) / 2) 1).comp
    (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1
  have h4_ev := ((tendsto_rpow_coreGamma_div_log_pow h3β 2).comp
    (tendsto_add_atTop_nat 1)).eventually_ge_atTop (16 * CW / CY)
  have h4b_ev := ((tendsto_rpow_coreGamma_div_log_pow one_pos 1).comp
    (tendsto_add_atTop_nat 1)).eventually_ge_atTop 4
  have h5_ev : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) ≤ F.cLower * ((n + 1 : ℕ) : ℝ) * (K * coreThreshold (n + 1)) ^ (1 - β) := by
    have hlim : Tendsto (fun n : ℕ ↦
        F.cLower * K ^ (1 - β) * ((n + 1 : ℕ) : ℝ) ^ (1 - (β - 1) * coreGamma (n + 1)))
        atTop atTop := by
      have hpow_ge : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ 1 - (β - 1) * coreGamma (n + 1) := by
        have hev := (tendsto_coreGamma_zero.comp (tendsto_add_atTop_nat 1)).eventually
          (eventually_le_nhds (by positivity : (0 : ℝ) < 1 / (2 * (β - 1))))
        filter_upwards [hev] with n hn
        have h1 : (β - 1) * coreGamma (n + 1) ≤ (β - 1) * (1 / (2 * (β - 1))) :=
          mul_le_mul_of_nonneg_left hn (sub_pos.mpr hβ1).le
        have h2 : (β - 1) * (1 / (2 * (β - 1))) = 1 / 2 := by
          field_simp [(sub_pos.mpr hβ1).ne']
        linarith
      have hbase := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop
        (mul_pos F.cLower_pos (Real.rpow_pos_of_pos hK_pos (1 - β)))
      exact tendsto_atTop_mono' atTop (by
        filter_upwards [hpow_ge] with n hge
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg F.cLower_pos.le (Real.rpow_nonneg hK_pos.le _))
        exact Real.rpow_le_rpow_of_exponent_le
          (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ n + 1)) hge) hbase
    filter_upwards [eventually_ge_atTop 3, hlim.eventually_ge_atTop 4] with n hn hge
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have ht_pos : 0 < coreThreshold (n + 1) :=
      zero_lt_one.trans_le (one_le_coreThreshold (by omega))
    have heq : F.cLower * ((n + 1 : ℕ) : ℝ) * (K * coreThreshold (n + 1)) ^ (1 - β) =
        F.cLower * K ^ (1 - β) * ((n + 1 : ℕ) : ℝ) ^ (1 - (β - 1) * coreGamma (n + 1)) := by
      rw [Real.mul_rpow hK_pos.le ht_pos.le, coreThreshold_eq, ← Real.rpow_mul hm_pos.le]
      have hcomb : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (coreGamma (n + 1) * (1 - β)) =
          ((n + 1 : ℕ) : ℝ) ^ (1 - (β - 1) * coreGamma (n + 1)) := by
        conv_lhs => lhs; rw [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      calc F.cLower * ((n + 1 : ℕ) : ℝ) *
            (K ^ (1 - β) * ((n + 1 : ℕ) : ℝ) ^ (coreGamma (n + 1) * (1 - β)))
          = F.cLower * K ^ (1 - β) *
              (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (coreGamma (n + 1) * (1 - β))) := by ring
        _ = F.cLower * K ^ (1 - β) *
              ((n + 1 : ℕ) : ℝ) ^ (1 - (β - 1) * coreGamma (n + 1)) := by rw [hcomb]
    linarith
  filter_upwards [eventually_ge_atTop (max 4 F.n₀), h1_ev, h2_ev, h3_ev, h4_ev, h4b_ev, h5_ev]
    with n hn hW_le ht_le htratio hYratio htlog hAcard
  let m : ℕ := n + 1
  have hm4 : 4 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hmf : F.n₀ ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_nat hm3)
  let W := F.weights m (Nat.succ_pos n)
  have hW_bound : totalWeight W ≤ CW * (m : ℝ) * Real.log (m : ℝ) := hW_le hmf
  have hW_ge_m : (m : ℝ) ≤ totalWeight W := F.n_le_totalWeight hmf
  let t : ℝ := coreThreshold m
  have ht1 : 1 ≤ t := one_le_coreThreshold hm3
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have h4log_le_t : 4 * Real.log (m : ℝ) ≤ t := by
    simp only [Function.comp_apply, one_mul, pow_one] at htlog
    have h1 : 4 * Real.log (m : ℝ) ≤ (m : ℝ) ^ coreGamma m :=
      (le_div_iff₀ hlog_pos).mp (by simpa [m] using htlog)
    rwa [← coreThreshold_eq] at h1
  have hLKt_le : L * (K * t) ≤ F.maxScale * Real.sqrt (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left ht_le (mul_nonneg hL_pos.le hK_pos.le)
    have h2 : L * K * (F.maxScale / (L * K) * Real.sqrt (m : ℝ)) =
        F.maxScale * Real.sqrt (m : ℝ) := by field_simp [(mul_pos hL_pos hK_pos).ne']
    linarith
  let A : Finset (Fin m) :=
    Finset.univ.filter fun v : Fin m ↦ K * t ≤ W.weight v ∧ W.weight v < L * (K * t)
  have hA_sub_core : A ⊆ weightCore W := fun v hv ↦ by
    rw [mem_weightCore, Fintype.card_fin]
    nlinarith [(Finset.mem_filter.mp hv).2.1]
  have hA_card : (F.cLower / 2) * (m : ℝ) * (K * t) ^ (1 - β) ≤ (A.card : ℝ) :=
    F.annulus_card_ge hβ1 hmf (one_le_mul_of_one_le_of_one_le hK_ge1 ht1) hLKt_le
  let scale : Fin m → ℝ := fun u ↦ ((m : ℝ) / totalWeight W) * W.weight u * t ^ (3 - β)
  -- Four bad event families.
  let badIn : Fin m → Set (SimpleGraph (Fin m)) := fun u ↦
    {G | u ∈ weightCore W ∧
      (incidentCount G u (A.erase u) : ℝ) ≤ (∑ v ∈ A.erase u, edgeProb W u v) / 2}
  let badDegLo : Fin m → Set (SimpleGraph (Fin m)) := fun v ↦
    {G | v ∈ weightCore W ∧
      (vertexDegree G v : ℝ) ≤ (∑ w ∈ Finset.univ.erase v, edgeProb W v w) / 2}
  let badOut : Fin m → Set (SimpleGraph (Fin m)) := fun u ↦
    {G | u ∈ weightCore W ∧
      3 * (∑ v ∈ (Finset.univ \ weightCore W).erase u, W.weight v * edgeProb W u v) +
        2 * t * (2 * Real.log (m : ℝ)) ≤
        incidentWeightSum G u ((Finset.univ \ weightCore W).erase u) W.weight}
  let badDegHi : Fin m → Set (SimpleGraph (Fin m)) := fun v ↦
    {G | 3 * W.weight v + 2 * (2 * Real.log (m : ℝ)) ≤ (vertexDegree G v : ℝ)}
  let goodEv : Set (SimpleGraph (Fin m)) :=
    {G | (∀ u ∈ weightCore W,
          M * scale u ≤ incidentWeightSum G u ((weightCore W).erase u) W.weight ∧
          incidentWeightSum G u ((Finset.univ \ weightCore W).erase u) W.weight ≤
            4 * CY * scale u ∧
          (4 * Real.log (m : ℝ)) * (4 * W.weight u) ≤ CY * scale u) ∧
        (∀ v ∈ weightCore W, W.weight v / 4 ≤ (vertexDegree G v : ℝ)) ∧
        (∀ v : Fin m, (vertexDegree G v : ℝ) ≤ 3 * W.weight v + 4 * Real.log (m : ℝ)) ∧
        4 * Real.log (m : ℝ) ≤ t}
  let badAll : Set (SimpleGraph (Fin m)) :=
    ((⋃ u : Fin m, badIn u) ∪ (⋃ v : Fin m, badDegLo v)) ∪
      ((⋃ u : Fin m, badOut u) ∪ (⋃ v : Fin m, badDegHi v))
  have hμDeg_ge : ∀ v : Fin m, W.weight v / 2 ≤ ∑ w ∈ Finset.univ.erase v, edgeProb W v w :=
    fun v ↦ by
      have hsum : ∑ w ∈ Finset.univ.erase v, edgeProb W v w =
          W.weight v * (totalWeight W - W.weight v) / totalWeight W := by
        simp only [edgeProb_eq, ← Finset.sum_div, ← Finset.mul_sum]
        congr 1; congr 1
        have htot : totalWeight W = ∑ w : Fin m, W.weight w :=
          (volume_univ W).symm.trans (volume_eq_sum W _)
        rw [htot, Finset.sum_erase_eq_sub (Finset.mem_univ v)]
      rw [hsum]
      have hw_le_half : W.weight v ≤ totalWeight W / 2 := by
        have hsq : (W.weight v) ^ 2 ≤ totalWeight W := by
          rw [← volume_univ, volume_eq_sum]
          exact W.max_sq_le_total v
        have h4 : (4 : ℝ) ≤ totalWeight W := by
          have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
          linarith
        nlinarith [W.weight_nonneg v]
      have h1 : totalWeight W / 2 ≤ totalWeight W - W.weight v := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (W.weight_nonneg v)
      calc W.weight v / 2
          = (W.weight v * (totalWeight W / 2)) / totalWeight W := by
            field_simp [(totalWeight_pos W).ne']
        _ ≤ W.weight v * (totalWeight W - W.weight v) / totalWeight W :=
            div_le_div_of_nonneg_right h2 (totalWeight_pos W).le
  have hμIn_lower : ∀ u : Fin m,
      (F.cLower / 4) * ((m : ℝ) / totalWeight W) * W.weight u * (K * t) ^ (2 - β) ≤
        ∑ v ∈ A.erase u, edgeProb W u v := fun u ↦ by
    have hAer_card : (F.cLower / 4) * (m : ℝ) * (K * t) ^ (1 - β) ≤ ((A.erase u).card : ℝ) := by
      have her : (A.card : ℝ) - 1 ≤ ((A.erase u).card : ℝ) := by
        by_cases huA : u ∈ A
        · rw [Finset.card_erase_of_mem huA, Nat.cast_sub (Finset.card_pos.mpr ⟨u, huA⟩),
            Nat.cast_one]
        · rw [Finset.erase_eq_of_notMem huA]; linarith
      linarith [hA_card, hAcard]
    have hsum : ((A.erase u).card : ℝ) * (W.weight u * (K * t) / totalWeight W) ≤
        ∑ v ∈ A.erase u, edgeProb W u v := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv ↦ by
        rw [edgeProb_eq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2.1
            (W.weight_nonneg u)) (totalWeight_pos W).le
    have hpow : (K * t) ^ (1 - β) * (K * t) = (K * t) ^ (2 - β) := by
      conv_lhs => rhs; rw [← Real.rpow_one (K * t)]
      rw [← Real.rpow_add (mul_pos hK_pos ht_pos)]; congr 1; ring
    have heq : ((F.cLower / 4) * (m : ℝ) * (K * t) ^ (1 - β)) *
        (W.weight u * (K * t) / totalWeight W) =
        (F.cLower / 4) * ((m : ℝ) / totalWeight W) * W.weight u * (K * t) ^ (2 - β) := by
      have hmul := congrArg
        (fun z ↦ (F.cLower / 4) * ((m : ℝ) / totalWeight W) * W.weight u * z) hpow
      linarith [show ((F.cLower / 4) * (m : ℝ) * (K * t) ^ (1 - β)) *
        (W.weight u * (K * t) / totalWeight W) =
        (F.cLower / 4) * ((m : ℝ) / totalWeight W) * W.weight u * ((K * t) ^ (1 - β) * (K * t))
        by ring]
    rw [← heq]
    exact (mul_le_mul_of_nonneg_right hAer_card
      (div_nonneg (mul_nonneg (W.weight_nonneg u) (mul_nonneg hK_pos.le ht_pos.le))
        (totalWeight_pos W).le)).trans hsum
  have h16log_le : ∀ u : Fin m, 16 * W.weight u * Real.log (m : ℝ) ≤ CY * scale u := fun u ↦ by
    have h1 : 16 * CW * (Real.log (m : ℝ)) ^ 2 ≤ CY * t ^ (3 - β) := by
      have hge1 := (le_div_iff₀ (sq_pos_of_pos hlog_pos)).mp hYratio
      have htr : (m : ℝ) ^ ((3 - β) * coreGamma m) = t ^ (3 - β) := by
        rw [show t = (m : ℝ) ^ coreGamma m from coreThreshold_eq m,
          ← Real.rpow_mul hm_pos.le, mul_comm]
      rw [htr] at hge1
      have hmul := mul_le_mul_of_nonneg_left hge1 hCY_pos.le
      have hsimp : CY * (16 * CW / CY * (Real.log (m : ℝ)) ^ 2) =
          16 * CW * (Real.log (m : ℝ)) ^ 2 := by field_simp [hCY_pos.ne']
      linarith
    have h2 : 16 * W.weight u * Real.log (m : ℝ) * (CW * (m : ℝ) * Real.log (m : ℝ)) ≤
        CY * (m : ℝ) * W.weight u * t ^ (3 - β) := by
      calc 16 * W.weight u * Real.log (m : ℝ) * (CW * (m : ℝ) * Real.log (m : ℝ))
          = (m : ℝ) * W.weight u * (16 * CW * (Real.log (m : ℝ)) ^ 2) := by ring
        _ ≤ (m : ℝ) * W.weight u * (CY * t ^ (3 - β)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hm_pos.le (W.weight_nonneg u))
        _ = CY * (m : ℝ) * W.weight u * t ^ (3 - β) := by ring
    calc 16 * W.weight u * Real.log (m : ℝ)
        = (16 * W.weight u * Real.log (m : ℝ) * (CW * (m : ℝ) * Real.log (m : ℝ))) /
            (CW * (m : ℝ) * Real.log (m : ℝ)) := by
          field_simp [(show 0 < CW * (m : ℝ) * Real.log (m : ℝ) by positivity).ne']
      _ ≤ (CY * (m : ℝ) * W.weight u * t ^ (3 - β)) / (CW * (m : ℝ) * Real.log (m : ℝ)) :=
          div_le_div_of_nonneg_right h2 (by positivity)
      _ ≤ (CY * (m : ℝ) * W.weight u * t ^ (3 - β)) / totalWeight W :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg hCY_pos.le hm_pos.le)
            (W.weight_nonneg u)) (Real.rpow_pos_of_pos ht_pos _).le) (totalWeight_pos W) hW_bound
      _ = CY * scale u := by simp only [scale]; ring
  -- Deterministic implication `goodEvᶜ ⊆ badAll`.
  have hcompl_sub : goodEvᶜ ⊆ badAll := by
    intro G hnotG
    by_contra hnotBad
    apply hnotG
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_, h4log_le_t⟩
    · have hIn : (∑ v ∈ A.erase u, edgeProb W u v) / 2 < (incidentCount G u (A.erase u) : ℝ) := by
        by_contra hle; push Not at hle
        exact hnotBad (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨u, hu, hle⟩)))
      have hOut : incidentWeightSum G u ((Finset.univ \ weightCore W).erase u) W.weight <
          3 * (∑ v ∈ (Finset.univ \ weightCore W).erase u, W.weight v * edgeProb W u v) +
            2 * t * (2 * Real.log (m : ℝ)) := by
        by_contra hle; push Not at hle
        exact hnotBad (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨u, hu, hle⟩)))
      have hwu_ge_t : t ≤ W.weight u := by simpa [Fintype.card_fin] using (mem_weightCore W u).mp hu
      have hscale_nonneg : 0 ≤ scale u :=
        mul_nonneg (mul_nonneg (div_nonneg hm_pos.le (totalWeight_pos W).le)
          (W.weight_nonneg u)) (Real.rpow_pos_of_pos ht_pos _).le
      -- (1) Core lower bound `M * scale u ≤ X`.
      have hX_ge : M * scale u ≤ incidentWeightSum G u ((weightCore W).erase u) W.weight := by
        have hsub_er : A.erase u ⊆ (weightCore W).erase u := Finset.erase_subset_erase u hA_sub_core
        have hsum_sub := incidentWeightSum_mono_subset G u hsub_er (fun v _ ↦ W.weight_nonneg v)
        have hA_wt : (K * t) * (incidentCount G u (A.erase u) : ℝ) ≤
            incidentWeightSum G u (A.erase u) W.weight := by
          rw [← incidentWeightSum_one, ← incidentWeightSum_const_mul]
          refine incidentWeightSum_mono_weight G u (A.erase u) fun v hv ↦ ?_
          rw [mul_one]
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2.1
        have hpow_Kt : (K * t) * (K * t) ^ (2 - β) = K ^ (3 - β) * t ^ (3 - β) := by
          conv_lhs => lhs; rw [← Real.rpow_one (K * t)]
          rw [← Real.rpow_add (mul_pos hK_pos ht_pos), show (1 : ℝ) + (2 - β) = 3 - β by ring,
            Real.mul_rpow hK_pos.le ht_pos.le]
        have hstep : (F.cLower / 8) * K ^ (3 - β) * scale u ≤
            (K * t) * (incidentCount G u (A.erase u) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hIn.le (mul_nonneg hK_pos.le ht_pos.le)
          have h2 : (K * t) * (((F.cLower / 4) * ((m : ℝ) / totalWeight W) *
              W.weight u * (K * t) ^ (2 - β)) / 2) ≤
              (K * t) * ((∑ v ∈ A.erase u, edgeProb W u v) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hμIn_lower u) (by norm_num))
              (mul_nonneg hK_pos.le ht_pos.le)
          refine (le_of_eq ?_).trans (h2.trans h1)
          simp only [scale]
          calc (F.cLower / 8) * K ^ (3 - β) * (((m : ℝ) / totalWeight W) * W.weight u * t ^ (3 - β))
              = (F.cLower / 8) * ((m : ℝ) / totalWeight W) * W.weight u *
                  (K ^ (3 - β) * t ^ (3 - β)) := by ring
            _ = (F.cLower / 8) * ((m : ℝ) / totalWeight W) * W.weight u *
                  ((K * t) * (K * t) ^ (2 - β)) := by rw [hpow_Kt]
            _ = (K * t) * (((F.cLower / 4) * ((m : ℝ) / totalWeight W) *
                  W.weight u * (K * t) ^ (2 - β)) / 2) := by ring
        have hM_step := mul_le_mul_of_nonneg_right hK_pow hscale_nonneg
        exact hM_step.trans (hstep.trans (hA_wt.trans hsum_sub))
      -- (2) Non-core upper bound `Y ≤ 4 * CY * scale u`.
      have hμOut_le : ∑ v ∈ (Finset.univ \ weightCore W).erase u, W.weight v * edgeProb W u v ≤
          CY * scale u := by
        have hflt_eq : Finset.univ.filter (fun v : Fin m ↦ W.weight v < t) =
            Finset.univ \ weightCore W := by
          ext v; simp [Finset.mem_sdiff, mem_weightCore, Fintype.card_fin, t]
        have hsq_sum : ∑ v ∈ (Finset.univ \ weightCore W).erase u, (W.weight v) ^ 2 ≤
            CY * (m : ℝ) * t ^ (3 - β) := by
          calc ∑ v ∈ (Finset.univ \ weightCore W).erase u, (W.weight v) ^ 2
              ≤ ∑ v ∈ Finset.univ \ weightCore W, (W.weight v) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  fun _ _ _ ↦ sq_nonneg _
            _ = ∑ v ∈ Finset.univ.filter (fun v : Fin m ↦ W.weight v < t), (W.weight v) ^ 2 := by
                rw [hflt_eq]
            _ ≤ CY * (m : ℝ) * t ^ (3 - β) := hY_bound m hmf ht1
        have hrew : ∑ v ∈ (Finset.univ \ weightCore W).erase u, W.weight v * edgeProb W u v =
            (W.weight u / totalWeight W) *
              ∑ v ∈ (Finset.univ \ weightCore W).erase u, (W.weight v) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by rw [edgeProb_eq]; ring
        rw [hrew]
        calc (W.weight u / totalWeight W) *
              ∑ v ∈ (Finset.univ \ weightCore W).erase u, (W.weight v) ^ 2
            ≤ (W.weight u / totalWeight W) * (CY * (m : ℝ) * t ^ (3 - β)) :=
              mul_le_mul_of_nonneg_left hsq_sum
                (div_nonneg (W.weight_nonneg u) (totalWeight_pos W).le)
          _ = CY * scale u := by simp only [scale]; ring
      have herr_Y : 2 * t * (2 * Real.log (m : ℝ)) ≤ CY * scale u := by
        have h1 : 2 * t * (2 * Real.log (m : ℝ)) ≤ 16 * W.weight u * Real.log (m : ℝ) := by
          nlinarith [hwu_ge_t, hlog_pos]
        exact h1.trans (h16log_le u)
      refine ⟨hX_ge, by linarith, ?_⟩
      linarith [h16log_le u]
    · have h1 : (∑ w ∈ Finset.univ.erase v, edgeProb W v w) / 2 < (vertexDegree G v : ℝ) := by
        by_contra hle; push Not at hle
        exact hnotBad (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨v, hv, hle⟩)))
      linarith [hμDeg_ge v]
    · by_contra hle; push Not at hle
      exact hnotBad (Or.inr (Or.inr (Set.mem_iUnion.mpr
        ⟨v, by simp only [badDegHi, Set.mem_ofPred_eq]; linarith⟩)))
  -- Probability bounds on the 4 bad families.
  have hprob_in : ∀ u : Fin m, (chungLuMeasure W).real (badIn u) ≤
      Real.exp (-(cCnt * (m : ℝ) ^ (((3 - β) / 2) * coreGamma m))) := fun u ↦ by
    by_cases hu : u ∈ weightCore W
    · have hwu_ge_t : t ≤ W.weight u := by simpa [Fintype.card_fin] using (mem_weightCore W u).mp hu
      have hμ_ge : 8 * cCnt * (m : ℝ) ^ (((3 - β) / 2) * coreGamma m) ≤
          ∑ v ∈ A.erase u, edgeProb W u v := by
        have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) ^ (((3 - β) / 2) * coreGamma m) := by
          simp only [pow_one] at htratio
          exact (one_le_div hlog_pos).mp htratio
        have ht_split : t * t ^ (2 - β) =
            (m : ℝ) ^ (((3 - β) / 2) * coreGamma m) *
              (m : ℝ) ^ (((3 - β) / 2) * coreGamma m) := by
          conv_lhs => lhs; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht_pos, show t = (m : ℝ) ^ coreGamma m from coreThreshold_eq m,
            ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]
          congr 1; ring
        have hK_split : (K * t) ^ (2 - β) = K ^ (2 - β) * t ^ (2 - β) :=
          Real.mul_rpow hK_pos.le ht_pos.le
        have hnum : 8 * cCnt * (m : ℝ) ^ (((3 - β) / 2) * coreGamma m) *
            (CW * (m : ℝ) * Real.log (m : ℝ)) ≤
            (F.cLower / 4) * (m : ℝ) * W.weight u * (K * t) ^ (2 - β) := by
          have h1 : 8 * cCnt * (m : ℝ) ^ (((3 - β) / 2) * coreGamma m) *
              (CW * (m : ℝ) * Real.log (m : ℝ)) =
              (F.cLower / 4) * (m : ℝ) * K ^ (2 - β) *
                ((m : ℝ) ^ (((3 - β) / 2) * coreGamma m) * Real.log (m : ℝ)) := by
            simp only [cCnt]; field_simp [hCW_pos.ne']; ring
          rw [h1, hK_split]
          calc (F.cLower / 4) * (m : ℝ) * K ^ (2 - β) *
                ((m : ℝ) ^ (((3 - β) / 2) * coreGamma m) * Real.log (m : ℝ))
              ≤ (F.cLower / 4) * (m : ℝ) * K ^ (2 - β) *
                  ((m : ℝ) ^ (((3 - β) / 2) * coreGamma m) *
                    (m : ℝ) ^ (((3 - β) / 2) * coreGamma m)) := by
                have hK2 : 0 ≤ K ^ (2 - β) := Real.rpow_nonneg hK_pos.le _
                have hcL4 : 0 ≤ F.cLower / 4 := by linarith [F.cLower_pos]
                gcongr
            _ = (F.cLower / 4) * (m : ℝ) * K ^ (2 - β) * (t * t ^ (2 - β)) := by rw [ht_split]
            _ ≤ (F.cLower / 4) * (m : ℝ) * K ^ (2 - β) * (W.weight u * t ^ (2 - β)) := by
                have hK2 : 0 ≤ K ^ (2 - β) := Real.rpow_nonneg hK_pos.le _
                have ht2 : 0 ≤ t ^ (2 - β) := Real.rpow_nonneg ht_pos.le _
                have hcL4 : 0 ≤ F.cLower / 4 := by linarith [F.cLower_pos]
                gcongr
            _ = (F.cLower / 4) * (m : ℝ) * W.weight u * (K ^ (2 - β) * t ^ (2 - β)) := by ring
        calc 8 * cCnt * (m : ℝ) ^ (((3 - β) / 2) * coreGamma m)
            = (8 * cCnt * (m : ℝ) ^ (((3 - β) / 2) * coreGamma m) *
                (CW * (m : ℝ) * Real.log (m : ℝ))) / (CW * (m : ℝ) * Real.log (m : ℝ)) := by
              field_simp [(show 0 < CW * (m : ℝ) * Real.log (m : ℝ) by positivity).ne']
          _ ≤ ((F.cLower / 4) * (m : ℝ) * W.weight u * (K * t) ^ (2 - β)) /
                (CW * (m : ℝ) * Real.log (m : ℝ)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ ((F.cLower / 4) * (m : ℝ) * W.weight u * (K * t) ^ (2 - β)) / totalWeight W :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [F.cLower_pos]) hm_pos.le)
                  (W.weight_nonneg u)) (Real.rpow_nonneg (mul_nonneg hK_pos.le ht_pos.le) _))
                (totalWeight_pos W) hW_bound
          _ = (F.cLower / 4) * ((m : ℝ) / totalWeight W) * W.weight u * (K * t) ^ (2 - β) := by ring
          _ ≤ ∑ v ∈ A.erase u, edgeProb W u v := hμIn_lower u
      have hsub : badIn u ⊆
          {G : SimpleGraph (Fin m) |
            (incidentCount G u (A.erase u) : ℝ) ≤ (∑ v ∈ A.erase u, edgeProb W u v) / 2} :=
        fun _ h ↦ h.2
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      refine (chungLu_incident_lower_chernoff W u (A.erase u) (Finset.notMem_erase u _)).trans ?_
      exact Real.exp_le_exp.mpr (by linarith)
    · have hempty : badIn u = ∅ := by
        ext G
        simp only [badIn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hu h.1
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  have hprob_degLo : ∀ v : Fin m, (chungLuMeasure W).real (badDegLo v) ≤
      Real.exp (-((1 / 16 : ℝ) * (m : ℝ) ^ (1 * coreGamma m))) := fun v ↦ by
    by_cases hv : v ∈ weightCore W
    · have hwv_ge_t : t ≤ W.weight v := by simpa [Fintype.card_fin] using (mem_weightCore W v).mp hv
      have hμ := hμDeg_ge v
      have hsub : badDegLo v ⊆
          {G : SimpleGraph (Fin m) |
            (vertexDegree G v : ℝ) ≤ (∑ w ∈ Finset.univ.erase v, edgeProb W v w) / 2} :=
        fun _ h ↦ h.2
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      refine (chungLu_degree_lower_chernoff W v).trans ?_
      refine Real.exp_le_exp.mpr ?_
      rw [one_mul, ← coreThreshold_eq]
      linarith
    · have hempty : badDegLo v = ∅ := by
        ext G
        simp only [badDegLo, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hv h.1
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  have hprob_out : ∀ u : Fin m, (chungLuMeasure W).real (badOut u) ≤ 1 / (m : ℝ) ^ 2 := fun u ↦ by
    have haM : ∀ v ∈ (Finset.univ \ weightCore W).erase u, W.weight v ≤ t := fun v hv ↦ by
      have hnot : v ∉ weightCore W := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).2
      rw [mem_weightCore, Fintype.card_fin, not_le] at hnot
      exact hnot.le
    have hsub : badOut u ⊆
        {G : SimpleGraph (Fin m) |
          3 * (∑ v ∈ (Finset.univ \ weightCore W).erase u, W.weight v * edgeProb W u v) +
            2 * t * (2 * Real.log (m : ℝ)) ≤
            incidentWeightSum G u ((Finset.univ \ weightCore W).erase u) W.weight} :=
      fun _ h ↦ h.2
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (chungLu_weighted_incident_upper_chernoff_simple W u
      ((Finset.univ \ weightCore W).erase u) (Finset.notMem_erase u _) W.weight ht_pos
      (fun v _ ↦ W.weight_nonneg v) haM (by positivity : 0 ≤ 2 * Real.log (m : ℝ))).trans_eq ?_
    rw [Real.exp_neg, show 2 * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (sq_pos_of_pos hm_pos), one_div]
  have hprob_degHi : ∀ v : Fin m, (chungLuMeasure W).real (badDegHi v) ≤ 1 / (m : ℝ) ^ 2 :=
    fun v ↦ by
      refine (chungLu_degree_upper_chernoff W v
        (by positivity : 0 ≤ 2 * Real.log (m : ℝ))).trans_eq ?_
      rw [Real.exp_neg, show 2 * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ 2) by
        rw [Real.log_pow]; norm_num, Real.exp_log (sq_pos_of_pos hm_pos), one_div]
  have hbad_le : (chungLuMeasure W).real badAll ≤ err n := by
    have hu0 := measureReal_union_le (μ := chungLuMeasure W)
      ((⋃ u : Fin m, badIn u) ∪ (⋃ v : Fin m, badDegLo v))
      ((⋃ u : Fin m, badOut u) ∪ (⋃ v : Fin m, badDegHi v))
    have hu1 := measureReal_union_le (μ := chungLuMeasure W)
      (⋃ u : Fin m, badIn u) (⋃ v : Fin m, badDegLo v)
    have hu2 := measureReal_union_le (μ := chungLuMeasure W)
      (⋃ u : Fin m, badOut u) (⋃ v : Fin m, badDegHi v)
    have h1 : (chungLuMeasure W).real (⋃ u : Fin m, badIn u) ≤
        (m : ℝ) * Real.exp (-(cCnt * (m : ℝ) ^ (((3 - β) / 2) * coreGamma m))) := by
      rw [show (⋃ u : Fin m, badIn u) = ⋃ u ∈ (Finset.univ : Finset (Fin m)), badIn u by
        ext G; simp]
      exact (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun u _ ↦ hprob_in u).trans_eq (by simp [Finset.sum_const]))
    have h2 : (chungLuMeasure W).real (⋃ v : Fin m, badDegLo v) ≤
        (m : ℝ) * Real.exp (-((1 / 16 : ℝ) * (m : ℝ) ^ (1 * coreGamma m))) := by
      rw [show (⋃ v : Fin m, badDegLo v) = ⋃ v ∈ (Finset.univ : Finset (Fin m)), badDegLo v by
        ext G; simp]
      exact (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun v _ ↦ hprob_degLo v).trans_eq (by simp [Finset.sum_const]))
    have h3 : (chungLuMeasure W).real (⋃ u : Fin m, badOut u) ≤ 1 / (m : ℝ) := by
      rw [show (⋃ u : Fin m, badOut u) = ⋃ u ∈ (Finset.univ : Finset (Fin m)), badOut u by
        ext G; simp]
      exact (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun u _ ↦ hprob_out u).trans_eq
          (by simp [Finset.sum_const]; field_simp [hm_pos.ne']))
    have h4 : (chungLuMeasure W).real (⋃ v : Fin m, badDegHi v) ≤ 1 / (m : ℝ) := by
      rw [show (⋃ v : Fin m, badDegHi v) = ⋃ v ∈ (Finset.univ : Finset (Fin m)), badDegHi v by
        ext G; simp]
      exact (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun v _ ↦ hprob_degHi v).trans_eq
          (by simp [Finset.sum_const]; field_simp [hm_pos.ne']))
    have hsum2 : (1 : ℝ) / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) := by ring
    linarith
  have hge := probReal_compl_ge (μ := chungLuMeasure W)
    (Set.toFinite goodEv).measurableSet hcompl_sub
  exact (sub_le_sub_left hbad_le 1).trans hge

private lemma incidentWeightSum_erase_split {V : Type*} [Fintype V] [DecidableEq V]
    (W : ChungLuWeights V) (G : SimpleGraph V) (u : V) (a : V → ℝ) :
    incidentWeightSum G u (Finset.univ.erase u) a =
      incidentWeightSum G u ((weightCore W).erase u) a +
        incidentWeightSum G u ((Finset.univ \ weightCore W).erase u) a := by
  have hun : Finset.univ.erase u =
      (weightCore W).erase u ∪ (Finset.univ \ weightCore W).erase u := by
    ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_sdiff]; tauto
  have hdj : Disjoint ((weightCore W).erase u) ((Finset.univ \ weightCore W).erase u) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv2)).2 (Finset.mem_of_mem_erase hv1)
  rw [hun, incidentWeightSum_union_of_disjoint G u hdj]

/-- **Claim 4.1 (Weight-Volume w.h.p. Theorem)** (`\label{claim:coreroute}`, `main.tex`,
lines 771–807): for every fixed $\beta \in [2, 3)$ and every power-law sequence family `F`,
with high probability every core vertex $u \in S_C$ satisfies
$\mathrm{Vol}_w(S_{\mathrm{in}}(u)) \ge \frac{3}{4} \mathrm{Vol}_w(\delta(u))$. -/
theorem claim_coreroute_whp_weightVolume {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3)
    (F : PowerLawSequenceFamily β) :
    Tendsto (fun n : ℕ ↦
      (chungLuMeasure (F.weights (n + 1) (Nat.succ_pos n))).real
        {G : SimpleGraph (Fin (n + 1)) |
          ∀ u ∈ weightCore (F.weights (n + 1) (Nat.succ_pos n)),
            (3 / 4 : ℝ) * incidentWeightSum G u (Finset.univ.erase u)
                (F.weights (n + 1) (Nat.succ_pos n)).weight ≤
              incidentWeightSum G u
                ((weightCore (F.weights (n + 1) (Nat.succ_pos n))).erase u)
                (F.weights (n + 1) (Nat.succ_pos n)).weight})
      atTop (𝓝 1) := by
  obtain ⟨CY, _, hmaster⟩ := core_concentration_master hβ2 hβ3 F 12 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmaster tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ probReal_le_one _)
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  intro u hu
  rcases hG.1 u hu with ⟨hX, hY, _⟩
  rw [incidentWeightSum_erase_split (F.weights (n + 1) (Nat.succ_pos n)) G u]
  linarith

/-- **Claim 4.1 (Realized Degree-Volume w.h.p. Theorem)** (`\label{claim:coreroute}`, `main.tex`,
lines 655–661, 771–807): for every fixed $\beta \in [2, 3)$ and every power-law sequence family `F`,
with high probability every core vertex $u \in S_C$ satisfies
$\mathrm{Vol}_{\deg}(S_{\mathrm{in}}(u)) \ge \frac{3}{4} \mathrm{Vol}_{\deg}(\delta(u))$
using realized graph degrees $\deg_G(v)$. -/
theorem claim_coreroute_whp_degreeVolume {β : ℝ} (hβ2 : 2 ≤ β) (hβ3 : β < 3)
    (F : PowerLawSequenceFamily β) :
    Tendsto (fun n : ℕ ↦
      (chungLuMeasure (F.weights (n + 1) (Nat.succ_pos n))).real
        {G : SimpleGraph (Fin (n + 1)) |
          ∀ u ∈ weightCore (F.weights (n + 1) (Nat.succ_pos n)),
            (3 / 4 : ℝ) * incidentWeightSum G u (Finset.univ.erase u)
                (fun v ↦ (vertexDegree G v : ℝ)) ≤
              incidentWeightSum G u
                ((weightCore (F.weights (n + 1) (Nat.succ_pos n))).erase u)
                (fun v ↦ (vertexDegree G v : ℝ))})
      atTop (𝓝 1) := by
  obtain ⟨CY, _, hmaster⟩ := core_concentration_master hβ2 hβ3 F 156 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmaster tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ probReal_le_one _)
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  rcases hG with ⟨hcore, hDegLo, hDegHi, h4log⟩
  intro u hu
  let W := F.weights (n + 1) (Nat.succ_pos n)
  rcases hcore u hu with ⟨hX, hY, hlog_scale⟩
  have hwu_ge_t : coreThreshold (n + 1) ≤ W.weight u := by
    simpa [Fintype.card_fin] using (mem_weightCore W u).mp hu
  have hX_deg : (1 / 4 : ℝ) * incidentWeightSum G u ((weightCore W).erase u) W.weight ≤
      incidentWeightSum G u ((weightCore W).erase u) (fun v ↦ (vertexDegree G v : ℝ)) := by
    rw [← incidentWeightSum_const_mul]
    refine incidentWeightSum_mono_weight G u ((weightCore W).erase u) fun v hv ↦ ?_
    linarith [hDegLo v (Finset.mem_of_mem_erase hv)]
  have hcnt_le : (incidentCount G u ((Finset.univ \ weightCore W).erase u) : ℝ) ≤
      (vertexDegree G u : ℝ) := by
    rw [vertexDegree_eq_incidentCount_erase]
    exact_mod_cast incidentCount_mono_subset G u
      (Finset.erase_subset_erase u (Finset.subset_univ _))
  have hY_deg_step :
      incidentWeightSum G u ((Finset.univ \ weightCore W).erase u)
          (fun v ↦ (vertexDegree G v : ℝ)) ≤
        3 * incidentWeightSum G u ((Finset.univ \ weightCore W).erase u) W.weight +
          (4 * Real.log ((n + 1 : ℕ) : ℝ)) *
            (incidentCount G u ((Finset.univ \ weightCore W).erase u) : ℝ) := by
    rw [← incidentWeightSum_one, ← incidentWeightSum_const_mul, ← incidentWeightSum_const_mul,
      ← incidentWeightSum_add_weight]
    refine incidentWeightSum_mono_weight G u ((Finset.univ \ weightCore W).erase u) fun v _ ↦ ?_
    rw [mul_one]
    exact hDegHi v
  have hdegu_le : (vertexDegree G u : ℝ) ≤ 4 * W.weight u := by
    linarith [hDegHi u, h4log, hwu_ge_t]
  have hlog_nonneg : 0 ≤ 4 * Real.log ((n + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact mul_nonneg (by norm_num) (Real.log_nonneg this)
  have hlog_mul_le : (4 * Real.log ((n + 1 : ℕ) : ℝ)) *
      (incidentCount G u ((Finset.univ \ weightCore W).erase u) : ℝ) ≤
      (4 * Real.log ((n + 1 : ℕ) : ℝ)) * (4 * W.weight u) :=
    mul_le_mul_of_nonneg_left (hcnt_le.trans hdegu_le) hlog_nonneg
  rw [incidentWeightSum_erase_split W G u]
  linarith

end WhpCoreRoute

end Papers.arxiv_2608_19538
