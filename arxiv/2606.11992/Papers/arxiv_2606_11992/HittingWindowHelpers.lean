module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.BinomialChebyshev
public import Papers.arxiv_2606_11992.Defs
public import Papers.arxiv_2606_11992.Inequalities
public import Papers.arxiv_2606_11992.RandomModels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Asymptotic and Binomial Degree Helpers for Hitting-Time Windows

This helper module supplies elementary logarithmic/exponential asymptotic limits and exact
binomial degree factorization lemmas for `subgraphBinomial G p`, imported and re-exported by
`Papers.«arxiv-2606.11992».HittingTimeWindow`.

## Main declarations

* `Papers.«arxiv-2606.11992».tendsto_log_div_self_zero`,
  `Papers.«arxiv-2606.11992».tendsto_log_mul_rpow_neg_zero`,
  `Papers.«arxiv-2606.11992».tendsto_log_pow_mul_rpow_neg_zero`,
  `Papers.«arxiv-2606.11992».one_sub_log_div_pow_ge_half_inv`: asymptotic bounds for `log n / n`.
* `Papers.«arxiv-2606.11992».subgraphBinomial_deg_le_real_eq`,
  `Papers.«arxiv-2606.11992».binomial_real_Iic_one_anti`,
  `Papers.«arxiv-2606.11992».subgraphBinomial_all_left_deg_ge_two_real_eq_prod`: exact binomial
  degree distribution and product factorization on one side of a balanced bipartite graph.

## Source correspondence

* `arxiv__1_.tex` (Section 3.1, lines 371–408).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory

section AsymptoticHelpers

/-- Elementary asymptotic `log n / n → 0` as `n → ∞`. -/
theorem tendsto_log_div_self_zero :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact div_nonneg (Real.log_nonneg hn_ge) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      calc
        Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ (2 : ℕ)) := by
          rw [Real.sq_sqrt (by positivity)]
        _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlog_le : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)).trans (by linarith)
    rw [div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
    calc
      Real.log (n : ℝ) * Real.sqrt (n : ℝ)
          = 2 * Real.log (Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by rw [hsq]
      _ ≤ 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
      _ = 2 * (n : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt (by positivity)]

/-- For any `c > 0`, `log n * n ^ (-c) → 0` as `n → ∞`. -/
theorem tendsto_log_mul_rpow_neg_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (n : ℝ) ^ (-c)) atTop (nhds 0) := by
  have hc2 : 0 < c / 2 := by linarith
  have hpow : Tendsto (fun n : ℕ ↦ (2 / c) * ((n : ℝ) ^ (c / 2))⁻¹) atTop (nhds 0) := by
    have h1 := ((_root_.tendsto_rpow_atTop hc2).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using tendsto_const_nhds.mul h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact mul_nonneg (Real.log_nonneg hn_ge) (Real.rpow_nonneg (by positivity) _)
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_eq : Real.log (n : ℝ) = (2 / c) * Real.log ((n : ℝ) ^ (c / 2)) := by
      rw [Real.log_rpow hn_pos]
      field_simp
    have hlog_le : Real.log ((n : ℝ) ^ (c / 2)) ≤ (n : ℝ) ^ (c / 2) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)).trans (by linarith)
    have hrpow_split : (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) = ((n : ℝ) ^ (c / 2))⁻¹ := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg (by positivity)]
      congr 1
      ring
    calc
      Real.log (n : ℝ) * (n : ℝ) ^ (-c)
          = (2 / c) * Real.log ((n : ℝ) ^ (c / 2)) * (n : ℝ) ^ (-c) := by rw [hlog_eq]
      _ ≤ (2 / c) * (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) := by gcongr
      _ = (2 / c) * ((n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c)) := by ring
      _ = (2 / c) * ((n : ℝ) ^ (c / 2))⁻¹ := by rw [hrpow_split]

/-- For any `c > 0` and `k : ℕ`, `(log n) ^ k * n ^ (-c) → 0` as `n → ∞`. -/
theorem tendsto_log_pow_mul_rpow_neg_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-c)) atTop (nhds 0) := by
  induction k generalizing c with
  | zero =>
    simp only [pow_zero, one_mul]
    have h1 := ((_root_.tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    exact (tendsto_congr fun n ↦ (Real.rpow_neg (Nat.cast_nonneg n) c).symm).mp h1
  | succ m ih =>
    have hc2 : 0 < c / 2 := by linarith
    have h1 := tendsto_log_mul_rpow_neg_zero hc2
    have h2 := ih hc2
    have hmul := h1.mul h2
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrpow : (n : ℝ) ^ (-(c / 2)) * (n : ℝ) ^ (-(c / 2)) = (n : ℝ) ^ (-c) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      ring
    calc
      (Real.log (n : ℝ) * (n : ℝ) ^ (-(c / 2))) *
          ((Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-(c / 2)))
          = (Real.log (n : ℝ)) ^ (m + 1) * ((n : ℝ) ^ (-(c / 2)) * (n : ℝ) ^ (-(c / 2))) := by
              rw [pow_succ']
              ring
      _ = (Real.log (n : ℝ)) ^ (m + 1) * (n : ℝ) ^ (-c) := by rw [hrpow]

/-- Lower bound `(1 - log n / n) ^ n ≥ (1 / 2) * n⁻¹` for all sufficiently large `n`. -/
theorem one_sub_log_div_pow_ge_half_inv :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ)⁻¹ ≤ (1 - Real.log (n : ℝ) / (n : ℝ)) ^ n := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlim_sq : Tendsto (fun n : ℕ ↦ 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ)))
      atTop (nhds 0) := by
    simpa [mul_assoc] using (tendsto_log_pow_mul_rpow_neg_zero 2 zero_lt_one).const_mul (2 : ℝ)
  have hsmall_x : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 2 :=
    (tendsto_log_div_self_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 4, hsmall_x, hlim_sq.eventually (gt_mem_nhds hlog2_pos)] with
    n hn4 hx_half hsq_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set x := Real.log (n : ℝ) / (n : ℝ)
  have hx_nonneg : 0 ≤ x := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
    (by positivity)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hlog_1mx : -Real.log (n : ℝ) - Real.log 2 ≤ (n : ℝ) * Real.log (1 - x) := by
    have hinv := Real.one_sub_inv_le_log_of_pos h1mx_pos
    have hbound : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
      have hpos_den : 0 < 1 - (-x - 2 * x ^ 2) := by nlinarith [sq_nonneg x]
      have hdiff : -x - 2 * x ^ 2 ≤ 1 - (1 - x)⁻¹ := by
        rw [le_sub_comm, inv_le_comm₀ h1mx_pos hpos_den, inv_le_iff_one_le_mul₀ hpos_den]
        nlinarith [sq_nonneg x]
      exact hdiff.trans hinv
    have hmul : (n : ℝ) * (-x - 2 * x ^ 2) ≤ (n : ℝ) * Real.log (1 - x) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    have hnx : (n : ℝ) * x = Real.log (n : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    have hnx2 : (n : ℝ) * (2 * x ^ 2) = 2 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ)) := by
      dsimp only [x]
      rw [Real.rpow_neg_one]
      field_simp
    linarith [hsq_lt]
  calc
    (1 / 2 : ℝ) * (n : ℝ)⁻¹
        = Real.exp (-Real.log 2) * Real.exp (-Real.log (n : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log hn_pos]
          ring
    _ = Real.exp (-Real.log (n : ℝ) - Real.log 2) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((n : ℝ) * Real.log (1 - x)) := Real.exp_le_exp.mpr hlog_1mx
    _ = (1 - x) ^ n := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1mx_pos, mul_comm]

end AsymptoticHelpers

section BinomialDegreeHelpers

variable {V : Type*} [Fintype V]

/-- The finset of edges of `G` incident to `v` has cardinality `deg G v`. -/
theorem card_incidentEdges_eq_deg (G : SimpleGraph V) (v : V) :
    #((by classical exact (edgeFin G).filter fun e ↦ v ∈ e) : Finset (Sym2 V)) = deg G v := by
  classical
  rw [deg_eq_degree, ← card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun (w : V) _ ↦ s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨mem_edgeFin_iff.mpr hw, Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    obtain ⟨heG, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hadj : G.Adj v w := mem_edgeFin_iff.mp heG
    exact ⟨w, (mem_neighborFinset G v w).mpr hadj, rfl⟩

/-- Under `subgraphBinomial G p`, graphs not contained in `G` have total probability zero. -/
private lemma subgraphBinomial_real_compl_subgraphs_eq_zero (G : SimpleGraph V) (p : unitInterval) :
    (subgraphBinomial G p).real
      ((((by classical exact Finset.univ.filter fun H : SimpleGraph V ↦ H ≤ G) :
        Finset (SimpleGraph V)) : Set (SimpleGraph V))ᶜ) = 0 := by
  classical
  have : Countable V := inferInstance
  have _ := isProbabilityMeasure_subgraphBinomial G p
  let allSub : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ H ≤ G
  have htot := subgraphBinomial_real_eq_sum G p allSub (fun H hH ↦ (Finset.mem_filter.mp hH).2)
  have htot_one :
      ∑ H ∈ allSub, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) = 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := allSub) (t := Finset.Iic (edgeCount G))
      (g := edgeCount)
      (fun H hH ↦ Finset.mem_Iic.mpr (edgeCount_mono (Finset.mem_filter.mp hH).2))
      (fun H ↦ (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H))
    rw [← hfib]
    have hterm : ∀ r ∈ Finset.Iic (edgeCount G),
        ∑ H ∈ allSub.filter (fun H ↦ edgeCount H = r),
          (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
        ((edgeCount G).choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (edgeCount G - r) := by
      intro r _
      have hconst : ∀ H ∈ allSub.filter (fun H ↦ edgeCount H = r),
          (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
            (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (edgeCount G - r) := fun H hH ↦ by
        rw [(Finset.mem_filter.mp hH).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have himg : (allSub.filter fun H ↦ edgeCount H = r).image edgeFin =
          (edgeFin G).powersetCard r := by
        ext E
        simp only [Finset.mem_image, Finset.mem_filter, allSub, Finset.mem_univ, true_and,
          Finset.mem_powersetCard]
        refine ⟨fun ⟨H, ⟨hHG, hHr⟩, hHE⟩ ↦ ⟨hHE ▸ edgeFin_mono hHG, hHE ▸ hHr⟩,
          fun ⟨hEG, hEr⟩ ↦ ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 V)), ⟨?_, ?_⟩, ?_⟩⟩
        · intro u w hadj; rw [fromEdgeSet_adj] at hadj
          exact mem_edgeFin_iff.mp (hEG hadj.1)
        · rw [edgeCount_eq_ncard, edgeSet_fromEdgeSet]
          have hdisj : Disjoint (E : Set (Sym2 V)) Sym2.diagSet := by
            rw [Set.disjoint_left]
            intro e heE heD
            exact G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG heE)) heD
          rw [hdisj.sdiff_eq_left, Set.ncard_coe_finset, hEr]
        · ext e
          simp only [mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
          exact ⟨fun h ↦ h.1, fun he ↦ ⟨he,
            G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))⟩⟩
      have hcard_eq : #(allSub.filter fun H ↦ edgeCount H = r) = (edgeCount G).choose r := by
        calc
          #(allSub.filter fun H ↦ edgeCount H = r)
              = #((allSub.filter fun H ↦ edgeCount H = r).image edgeFin) := by
                  symm
                  refine Finset.card_image_of_injOn fun H₁ _ H₂ _ h12 ↦ ?_
                  ext u w
                  have h1 : s(u, w) ∈ edgeFin H₁ ↔ s(u, w) ∈ edgeFin H₂ := by rw [h12]
                  simpa [mem_edgeFin_iff, mem_edgeSet] using h1
          _ = #((edgeFin G).powersetCard r) := by rw [himg]
          _ = (edgeCount G).choose r := by rw [Finset.card_powersetCard, edgeCount_def]
      rw [hcard_eq]
      ring
    rw [Finset.sum_congr rfl hterm]
    exact binomial_pmf_sum_one (edgeCount G) p
  have hadd := measureReal_add_measureReal_compl (μ := subgraphBinomial G p)
    (s := (allSub : Set (SimpleGraph V))) (Set.toFinite _).measurableSet
  rw [probReal_univ, htot, htot_one] at hadd
  linarith

/-- Under `subgraphBinomial G p`, the degree of a fixed vertex `v` is distributed as
`Bin(deg G v, p)`; hence `ℙ(deg_{G_p}(v) ≤ k) = ℙ(Bin(deg G v, p) ≤ k)`. -/
theorem subgraphBinomial_deg_le_real_eq (G : SimpleGraph V) (p : unitInterval) (v : V) (k : ℕ) :
    (subgraphBinomial G p).real {H : SimpleGraph V | deg H v ≤ k} =
      (Bin(deg G v, p)).real (Set.Iic k) := by
  classical
  have : Countable V := inferInstance
  have _ := isProbabilityMeasure_subgraphBinomial G p
  let allSub : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ H ≤ G
  let good : Finset (SimpleGraph V) := allSub.filter fun H ↦ deg H v ≤ k
  have hmeas_eq : (subgraphBinomial G p).real {H : SimpleGraph V | deg H v ≤ k} =
      (subgraphBinomial G p).real (good : Set (SimpleGraph V)) := by
    have h1 := measureReal_inter_add_sdiff (μ := subgraphBinomial G p)
      (s := {H : SimpleGraph V | deg H v ≤ k}) (t := (allSub : Set (SimpleGraph V)))
      (Set.toFinite _).measurableSet
    have hcompl0 : (subgraphBinomial G p).real ((allSub : Set (SimpleGraph V))ᶜ) = 0 := by
      convert subgraphBinomial_real_compl_subgraphs_eq_zero G p
    have hcomp_zero : (subgraphBinomial G p).real
        ({H : SimpleGraph V | deg H v ≤ k} \ (allSub : Set (SimpleGraph V))) = 0 :=
      measureReal_mono_null (fun _ hH ↦ hH.2) hcompl0
    have hinter_eq : ({H : SimpleGraph V | deg H v ≤ k} ∩ (allSub : Set (SimpleGraph V))) =
        (good : Set (SimpleGraph V)) := by
      ext H
      simp [good, and_comm]
    rw [hinter_eq, hcomp_zero, add_zero] at h1
    exact h1.symm
  rw [hmeas_eq, subgraphBinomial_real_eq_sum G p good
    (fun H hH ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2),
    binomial_real_Iic_eq_sum, Nat.range_succ_eq_Iic]
  let Iv : Finset (Sym2 V) := (edgeFin G).filter fun e ↦ v ∈ e
  let Ov : Finset (Sym2 V) := (edgeFin G).filter fun e ↦ v ∉ e
  have hIv_card : #Iv = deg G v := by
    convert card_incidentEdges_eq_deg G v
  have hOv_card : #Ov = edgeCount G - deg G v := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := edgeFin G) (p := fun e ↦ v ∈ e)
    change #Iv + #Ov = #(edgeFin G) at hsplit
    rw [hIv_card, ← edgeCount_def] at hsplit
    omega
  have hdisj_IO : Disjoint Iv Ov :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion_IO : Iv ∪ Ov = edgeFin G := by
    ext e
    simp only [Iv, Ov, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdeg_eq_inter : ∀ H : SimpleGraph V, H ≤ G → deg H v = #(edgeFin H ∩ Iv) := by
    intro H hHG
    rw [← card_incidentEdges_eq_deg H v]
    congr 1
    ext e
    simp only [Iv, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨heH, hve⟩ ↦ ⟨heH, edgeFin_mono hHG heH, hve⟩, fun ⟨heH, _, hve⟩ ↦ ⟨heH, hve⟩⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := good) (t := Finset.Iic k)
    (g := fun H ↦ deg H v)
    (fun H hH ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hH).2)
    (fun H ↦ (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H))
  rw [← hfib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  by_cases hrd : deg G v < r
  · rw [Nat.choose_eq_zero_of_lt hrd, Nat.cast_zero, zero_mul, zero_mul]
    have hemp : good.filter (fun H ↦ deg H v = r) = ∅ := by
      ext H
      simp only [Finset.mem_filter, good, allSub, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro ⟨hHG, _⟩ hdeg_r
      have hle : deg H v ≤ deg G v := by
        rw [hdeg_eq_inter H hHG, ← hIv_card]
        exact Finset.card_le_card Finset.inter_subset_right
      omega
    rw [hemp, Finset.sum_empty]
  · push Not at hrd
    let F_r : Finset (SimpleGraph V) := good.filter fun H ↦ deg H v = r
    have hfib_s := Finset.sum_fiberwise_of_maps_to (s := F_r)
      (t := Finset.Iic (edgeCount G - deg G v))
      (g := fun H ↦ #(edgeFin H ∩ Ov))
      (fun H _ ↦ Finset.mem_Iic.mpr
        ((Finset.card_le_card Finset.inter_subset_right).trans_eq hOv_card))
      (fun H ↦ (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H))
    change ∑ H ∈ F_r, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
      ((deg G v).choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (deg G v - r)
    rw [← hfib_s]
    have hterm_s : ∀ s ∈ Finset.Iic (edgeCount G - deg G v),
        ∑ H ∈ F_r.filter (fun H ↦ #(edgeFin H ∩ Ov) = s),
          (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
        ((deg G v).choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (deg G v - r) *
          (((edgeCount G - deg G v).choose s : ℝ) *
            (p : ℝ) ^ s * (1 - (p : ℝ)) ^ ((edgeCount G - deg G v) - s)) := by
      intro s hs
      have hs_le : s ≤ edgeCount G - deg G v := Finset.mem_Iic.mp hs
      have hconst : ∀ H ∈ F_r.filter (fun H ↦ #(edgeFin H ∩ Ov) = s),
          (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
            (p : ℝ) ^ (r + s) * (1 - (p : ℝ)) ^ (edgeCount G - (r + s)) := by
        intro H hH
        obtain ⟨hFr, hsH⟩ := Finset.mem_filter.mp hH
        obtain ⟨hgood, hrH⟩ := Finset.mem_filter.mp hFr
        have hHG : H ≤ G := (Finset.mem_filter.mp (Finset.mem_filter.mp hgood).1).2
        have hedg : edgeCount H = r + s := by
          rw [edgeCount_def, ← Finset.inter_eq_left.mpr (edgeFin_mono hHG), ← hunion_IO,
            Finset.inter_union_distrib_left,
            Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left
              Finset.inter_subset_right (Finset.disjoint_of_subset_right
                Finset.inter_subset_right hdisj_IO)),
            ← hdeg_eq_inter H hHG, hrH, hsH]
        rw [hedg]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_rs : #(F_r.filter fun H ↦ #(edgeFin H ∩ Ov) = s) =
          (deg G v).choose r * (edgeCount G - deg G v).choose s := by
        rw [← hOv_card, ← hIv_card, ← Finset.card_powersetCard, ← Finset.card_powersetCard,
          ← Finset.card_product]
        refine Finset.card_bij
          (fun (H : SimpleGraph V) _ ↦ (edgeFin H ∩ Iv, edgeFin H ∩ Ov)) ?_ ?_ ?_
        · intro H hH
          obtain ⟨hFr, hsH⟩ := Finset.mem_filter.mp hH
          obtain ⟨hsub_k, hrH⟩ := Finset.mem_filter.mp hFr
          have hHG : H ≤ G := (Finset.mem_filter.mp (Finset.mem_filter.mp hsub_k).1).2
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          exact ⟨⟨Finset.inter_subset_right, by rw [← hdeg_eq_inter H hHG, hrH]⟩,
            ⟨Finset.inter_subset_right, hsH⟩⟩
        · intro H₁ h₁ H₂ h₂ heq
          obtain ⟨hFr₁, _⟩ := Finset.mem_filter.mp h₁
          obtain ⟨hFr₂, _⟩ := Finset.mem_filter.mp h₂
          have hHG₁ : H₁ ≤ G :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hFr₁).1).1).2
          have hHG₂ : H₂ ≤ G :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hFr₂).1).1).2
          have he₁ : edgeFin H₁ = (edgeFin H₁ ∩ Iv) ∪ (edgeFin H₁ ∩ Ov) := by
            rw [← Finset.inter_union_distrib_left, hunion_IO,
              Finset.inter_eq_left.mpr (edgeFin_mono hHG₁)]
          have he₂ : edgeFin H₂ = (edgeFin H₂ ∩ Iv) ∪ (edgeFin H₂ ∩ Ov) := by
            rw [← Finset.inter_union_distrib_left, hunion_IO,
              Finset.inter_eq_left.mpr (edgeFin_mono hHG₂)]
          have hfin_eq : edgeFin H₁ = edgeFin H₂ := by
            rw [he₁, he₂, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
          ext u w
          have h1 : s(u, w) ∈ edgeFin H₁ ↔ s(u, w) ∈ edgeFin H₂ := by rw [hfin_eq]
          simpa [mem_edgeFin_iff, mem_edgeSet] using h1
        · rintro ⟨E₁, E₂⟩ hprod
          rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hprod
          obtain ⟨⟨hE₁_sub, hE₁_card⟩, ⟨hE₂_sub, hE₂_card⟩⟩ := hprod
          have hEG : E₁ ∪ E₂ ⊆ edgeFin G := by
            rw [← hunion_IO]
            exact Finset.union_subset_union hE₁_sub hE₂_sub
          obtain ⟨H, hH_fin⟩ : ∃ H : SimpleGraph V, edgeFin H = E₁ ∪ E₂ := by
            refine ⟨SimpleGraph.fromEdgeSet (((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V))), ?_⟩
            ext e
            simp only [mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
            exact ⟨fun h ↦ h.1,
              fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))⟩⟩
          have hHG : H ≤ G := by
            intro u w hadj
            have he : s(u, w) ∈ edgeFin H := mem_edgeFin_iff.mpr hadj
            rw [hH_fin] at he
            exact mem_edgeFin_iff.mp (hEG he)
          have hE₁_eq : edgeFin H ∩ Iv = E₁ := by
            dsimp only at hE₁_sub hE₂_sub
            rw [hH_fin, Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr hE₁_sub,
              Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left hE₂_sub hdisj_IO.symm),
              Finset.union_empty]
          have hE₂_eq : edgeFin H ∩ Ov = E₂ := by
            dsimp only at hE₁_sub hE₂_sub
            rw [hH_fin, Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp
                (Finset.disjoint_of_subset_left hE₁_sub hdisj_IO),
              Finset.inter_eq_left.mpr hE₂_sub, Finset.empty_union]
          have hdeg_r : deg H v = r := by
            rw [hdeg_eq_inter H hHG, hE₁_eq, hE₁_card]
          have hH_mem : H ∈ F_r.filter (fun H ↦ #(edgeFin H ∩ Ov) = s) := by
            simp only [F_r, good, allSub, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨⟨hHG, hdeg_r ▸ Finset.mem_Iic.mp hr⟩, hdeg_r⟩, hE₂_eq ▸ hE₂_card⟩
          exact ⟨H, hH_mem, Prod.ext hE₁_eq hE₂_eq⟩
      rw [hcard_rs, Nat.cast_mul, pow_add]
      have hexp_eq : edgeCount G - (r + s) = (deg G v - r) + ((edgeCount G - deg G v) - s) := by
        have hdv_le : deg G v ≤ edgeCount G := by
          rw [← hIv_card, edgeCount_def]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        omega
      rw [hexp_eq, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm_s, ← Finset.mul_sum,
      binomial_pmf_sum_one (edgeCount G - deg G v) p, mul_one]

/-- Anti-monotonicity of `d ↦ ℙ(Bin(d, p) ≤ 1)`. -/
theorem binomial_real_Iic_one_anti (p : unitInterval) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    (Bin(d₂, p)).real (Set.Iic 1) ≤ (Bin(d₁, p)).real (Set.Iic 1) := by
  induction hd with
  | refl => exact le_rfl
  | @step m hm ih =>
    suffices hstep : (Bin(m + 1, p)).real (Set.Iic 1) ≤ (Bin(m, p)).real (Set.Iic 1) from
      hstep.trans ih
    rw [binomial_real_Iic_eq_sum, binomial_real_Iic_eq_sum,
      Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one,
      pow_zero, Nat.sub_zero, Nat.choose_one_right, pow_one, one_mul, Nat.add_sub_cancel]
    rcases eq_or_ne m 0 with rfl | hm_pos
    · simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, pow_zero, pow_one,
        Nat.cast_one, one_mul]
      linarith
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_pos
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
      have hp1 : (p : ℝ) ≤ 1 := p.2.2
      have hpow_m : (1 - (p : ℝ)) ^ m = (1 - (p : ℝ)) ^ (m - 1) * (1 - (p : ℝ)) := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      have hpow_m1 : (1 - (p : ℝ)) ^ (m + 1) = (1 - (p : ℝ)) ^ (m - 1) * (1 - (p : ℝ)) ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_m, hpow_m1, Nat.cast_add, Nat.cast_one]
      have hnonneg : 0 ≤ (1 - (p : ℝ)) ^ (m - 1) := pow_nonneg (by linarith) _
      have hquad : (1 - (p : ℝ)) ^ 2 + ((m : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) ≤
          (1 - (p : ℝ)) + (m : ℝ) * (p : ℝ) := by
        have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [sq_nonneg (p : ℝ)]
      calc
        (1 - (p : ℝ)) ^ (m - 1) * (1 - (p : ℝ)) ^ 2 +
            ((m : ℝ) + 1) * (p : ℝ) * ((1 - (p : ℝ)) ^ (m - 1) * (1 - (p : ℝ)))
            = (1 - (p : ℝ)) ^ (m - 1) *
                ((1 - (p : ℝ)) ^ 2 + ((m : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) := by ring
        _ ≤ (1 - (p : ℝ)) ^ (m - 1) * ((1 - (p : ℝ)) + (m : ℝ) * (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hquad hnonneg
        _ = (1 - (p : ℝ)) ^ (m - 1) * (1 - (p : ℝ)) +
              (m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (m - 1) := by ring

/-- In a balanced bipartite graph `G` with parts `(A, B)`, the probability under
`subgraphBinomial G p` that every vertex in `A` has degree at least `2` factors as the product
over `a ∈ A` of `1 - ℙ(Bin(deg_G(a), p) ≤ 1)`. -/
theorem subgraphBinomial_all_left_deg_ge_two_real_eq_prod [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {n : ℕ} (hbal : IsBalancedBipartite G A B n) (p : unitInterval) :
    (subgraphBinomial G p).real {H : SimpleGraph V | ∀ a ∈ A, 2 ≤ deg H a} =
      ∏ a ∈ A, (1 - (Bin(deg G a, p)).real (Set.Iic 1)) := by
  classical
  have : Countable V := inferInstance
  have _ := isProbabilityMeasure_subgraphBinomial G p
  let allSub : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ H ≤ G
  let good : Finset (SimpleGraph V) := allSub.filter fun H ↦ ∀ a ∈ A, 2 ≤ deg H a
  have hmeas_eq : (subgraphBinomial G p).real {H : SimpleGraph V | ∀ a ∈ A, 2 ≤ deg H a} =
      (subgraphBinomial G p).real (good : Set (SimpleGraph V)) := by
    have h1 := measureReal_inter_add_sdiff (μ := subgraphBinomial G p)
      (s := {H : SimpleGraph V | ∀ a ∈ A, 2 ≤ deg H a}) (t := (allSub : Set (SimpleGraph V)))
      (Set.toFinite _).measurableSet
    have hcompl0 : (subgraphBinomial G p).real ((allSub : Set (SimpleGraph V))ᶜ) = 0 := by
      convert subgraphBinomial_real_compl_subgraphs_eq_zero G p
    have hcomp_zero : (subgraphBinomial G p).real
        ({H : SimpleGraph V | ∀ a ∈ A, 2 ≤ deg H a} \ (allSub : Set (SimpleGraph V))) = 0 :=
      measureReal_mono_null (fun _ hH ↦ hH.2) hcompl0
    have hinter_eq : ({H : SimpleGraph V | ∀ a ∈ A, 2 ≤ deg H a} ∩ (allSub : Set (SimpleGraph V))) =
        (good : Set (SimpleGraph V)) := by
      ext H
      simp [good, and_comm]
    rw [hinter_eq, hcomp_zero, add_zero] at h1
    exact h1.symm
  rw [hmeas_eq, subgraphBinomial_real_eq_sum G p good
    (fun H hH ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2)]
  let Ia : V → Finset (Sym2 V) := fun a ↦ (edgeFin G).filter fun e ↦ a ∈ e
  have hIa_card : ∀ a : V, #(Ia a) = deg G a := fun a ↦ by
    convert card_incidentEdges_eq_deg G a
  have hIa_disj : Set.PairwiseDisjoint (A : Set V) Ia := by
    intro u hu w hw huw
    change Disjoint (Ia u) (Ia w)
    rw [Finset.disjoint_left]
    intro e heu hew
    obtain ⟨heG, hue⟩ := Finset.mem_filter.mp heu
    obtain ⟨_, hwe⟩ := Finset.mem_filter.mp hew
    obtain ⟨x, y⟩ := e
    have hadj : G.Adj x y := mem_edgeFin_iff.mp heG
    simp only [Sym2.mem_iff] at hue hwe
    rcases hue with rfl | rfl <;> rcases hwe with rfl | rfl
    · exact huw rfl
    · exact Set.disjoint_left.mp hbal.1.disjoint hw (hbal.1.mem_of_mem_adj hu hadj)
    · exact Set.disjoint_left.mp hbal.1.disjoint hw (hbal.1.mem_of_mem_adj hu hadj.symm)
    · exact huw rfl
  have hIa_union : A.biUnion Ia = edgeFin G := by
    ext e
    simp only [Ia, Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ?_⟩
    obtain ⟨x, y⟩ := e
    have hadj : G.Adj x y := mem_edgeFin_iff.mp he
    have hx_all : x ∈ A ∨ x ∈ B := Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ x)
    rcases hx_all with hxA | hxB
    · exact ⟨x, hxA, he, Sym2.mem_mk_left x y⟩
    · exact ⟨y, hbal.1.mem_of_mem_adj' hxB hadj.symm, he, Sym2.mem_mk_right x y⟩
  let Fam : V → Finset (Finset (Sym2 V)) := fun a ↦ (Ia a).powerset.filter fun E ↦ 2 ≤ #E
  have hfam_sum : ∀ a ∈ A,
      ∑ E ∈ Fam a, (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (deg G a - #E) =
        1 - (Bin(deg G a, p)).real (Set.Iic 1) := by
    intro a _
    have htot_a : ∑ E ∈ (Ia a).powerset, (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (deg G a - #E) = 1 := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Ia a).powerset)
        (t := Finset.Iic (deg G a)) (g := Finset.card)
        (fun E hE ↦ Finset.mem_Iic.mpr
          ((Finset.card_le_card (Finset.mem_powerset.mp hE)).trans_eq (hIa_card a)))
        (fun E ↦ (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (deg G a - #E))
      rw [← hfib]
      have hterm : ∀ r ∈ Finset.Iic (deg G a),
          ∑ E ∈ (Ia a).powerset.filter (fun E ↦ #E = r),
            (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (deg G a - #E) =
          ((deg G a).choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (deg G a - r) := by
        intro r _
        have hconst : ∀ E ∈ (Ia a).powerset.filter (fun E ↦ #E = r),
            (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (deg G a - #E) =
              (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (deg G a - r) := fun E hE ↦ by
          rw [(Finset.mem_filter.mp hE).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hpc : (Ia a).powerset.filter (fun E ↦ #E = r) = (Ia a).powersetCard r := by
          ext E; simp [Finset.mem_powersetCard]
        rw [hpc, Finset.card_powersetCard, hIa_card a]
        ring
      rw [Finset.sum_congr rfl hterm]
      exact binomial_pmf_sum_one (deg G a) p
    have hlow_a : ∑ E ∈ (Ia a).powerset.filter (fun E ↦ ¬ (2 ≤ #E)),
        (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (deg G a - #E) =
        (Bin(deg G a, p)).real (Set.Iic 1) := by
      rw [binomial_real_Iic_eq_sum, Nat.range_succ_eq_Iic]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Ia a).powerset.filter (fun E ↦ ¬ (2 ≤ #E)))
        (t := Finset.Iic 1) (g := Finset.card)
        (fun E hE ↦ Finset.mem_Iic.mpr (by have := (Finset.mem_filter.mp hE).2; omega))
        (fun E ↦ (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (deg G a - #E))
      rw [← hfib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 : r ≤ 1 := Finset.mem_Iic.mp hr
      have hconst : ∀ E ∈ ((Ia a).powerset.filter (fun E ↦ ¬ (2 ≤ #E))).filter (fun E ↦ #E = r),
          (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (deg G a - #E) =
            (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (deg G a - r) := fun E hE ↦ by
        rw [(Finset.mem_filter.mp hE).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hpc : ((Ia a).powerset.filter (fun E ↦ ¬ (2 ≤ #E))).filter (fun E ↦ #E = r) =
          (Ia a).powersetCard r := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ ↦ ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub, by omega⟩, hc⟩⟩
      rw [hpc, Finset.card_powersetCard, hIa_card a]
      ring
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Ia a).powerset)
      (p := fun E ↦ 2 ≤ #E)
      (f := fun E ↦ (p : ℝ) ^ #E * (1 - (p : ℝ)) ^ (deg G a - #E))
    dsimp only [Fam]
    linarith
  have hprod_eq : ∏ a ∈ A, (1 - (Bin(deg G a, p)).real (Set.Iic 1)) =
      ∑ choice : ∀ a : ↥A, ↥(Fam a.1),
        ∏ a : ↥A, (p : ℝ) ^ #(choice a).1 * (1 - (p : ℝ)) ^ (deg G a.1 - #(choice a).1) := by
    rw [← Finset.prod_coe_sort A (fun a ↦ 1 - (Bin(deg G a, p)).real (Set.Iic 1))]
    have h1 : ∏ a : ↥A, (1 - (Bin(deg G a, p)).real (Set.Iic 1)) =
        ∏ a : ↥A, ∑ E : ↥(Fam a.1),
          (p : ℝ) ^ #E.1 * (1 - (p : ℝ)) ^ (deg G a.1 - #E.1) := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [← hfam_sum a.1 a.2, ← Finset.sum_coe_sort (Fam a.1)]
    rw [h1, Fintype.prod_sum]
  rw [hprod_eq]
  symm
  refine Finset.sum_bij
    (fun (choice : ∀ a : ↥A, ↥(Fam a.1)) _ ↦
      SimpleGraph.fromEdgeSet (((Finset.univ : Finset ↥A).biUnion fun a ↦ (choice a).1) :
        Set (Sym2 V)))
    ?_ ?_ ?_ ?_
  · intro choice _
    let E := (Finset.univ : Finset ↥A).biUnion fun a ↦ (choice a).1
    let H := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
    have hEG : E ⊆ edgeFin G := by
      rw [← hIa_union]
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨a, _, hea⟩
      exact Finset.mem_biUnion.mpr
        ⟨a.1, a.2, Finset.mem_powerset.mp (Finset.mem_filter.mp (choice a).2).1 hea⟩
    have hH_fin : edgeFin H = E := by
      ext e
      simp only [H, mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))⟩⟩
    have hHG : H ≤ G := by
      intro u w hadj
      rw [fromEdgeSet_adj] at hadj
      exact mem_edgeFin_iff.mp (hEG hadj.1)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHG⟩, fun a haA ↦ ?_⟩
    let incH : Finset (Sym2 V) := (edgeFin H).filter fun e ↦ a ∈ e
    have hdeg_eq : #incH = deg H a := by convert card_incidentEdges_eq_deg H a
    have hsub : (choice ⟨a, haA⟩).1 ⊆ incH := by
      intro e he
      refine Finset.mem_filter.mpr ⟨hH_fin ▸ Finset.mem_biUnion.mpr
        ⟨⟨a, haA⟩, Finset.mem_univ _, he⟩, ?_⟩
      exact (Finset.mem_filter.mp
        (Finset.mem_powerset.mp (Finset.mem_filter.mp (choice ⟨a, haA⟩).2).1 he)).2
    rw [← hdeg_eq]
    exact (Finset.mem_filter.mp (choice ⟨a, haA⟩).2).2.trans (Finset.card_le_card hsub)
  · intro c₁ _ c₂ _ h
    ext a e
    have hfin : edgeFin (SimpleGraph.fromEdgeSet
        (((Finset.univ : Finset ↥A).biUnion fun x ↦ (c₁ x).1) : Set (Sym2 V))) =
      edgeFin (SimpleGraph.fromEdgeSet
        (((Finset.univ : Finset ↥A).biUnion fun x ↦ (c₂ x).1) : Set (Sym2 V))) := by rw [h]
    have hc1_sub : ∀ x : ↥A, (c₁ x).1 ⊆ Ia x.1 := fun x ↦
      Finset.mem_powerset.mp (Finset.mem_filter.mp (c₁ x).2).1
    have hc2_sub : ∀ x : ↥A, (c₂ x).1 ⊆ Ia x.1 := fun x ↦
      Finset.mem_powerset.mp (Finset.mem_filter.mp (c₂ x).2).1
    have hE1G : ((Finset.univ : Finset ↥A).biUnion fun x ↦ (c₁ x).1) ⊆ edgeFin G := by
      rw [← hIa_union]
      intro e' he'
      rcases Finset.mem_biUnion.mp he' with ⟨x, _, hex⟩
      exact Finset.mem_biUnion.mpr ⟨x.1, x.2, hc1_sub x hex⟩
    have hE2G : ((Finset.univ : Finset ↥A).biUnion fun x ↦ (c₂ x).1) ⊆ edgeFin G := by
      rw [← hIa_union]
      intro e' he'
      rcases Finset.mem_biUnion.mp he' with ⟨x, _, hex⟩
      exact Finset.mem_biUnion.mpr ⟨x.1, x.2, hc2_sub x hex⟩
    have h1 : edgeFin (SimpleGraph.fromEdgeSet
        (((Finset.univ : Finset ↥A).biUnion fun x ↦ (c₁ x).1) : Set (Sym2 V))) =
        (Finset.univ : Finset ↥A).biUnion fun x ↦ (c₁ x).1 := by
      ext e'
      simp only [mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h' ↦ h'.1,
        fun he' ↦ ⟨he', G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hE1G he'))⟩⟩
    have h2 : edgeFin (SimpleGraph.fromEdgeSet
        (((Finset.univ : Finset ↥A).biUnion fun x ↦ (c₂ x).1) : Set (Sym2 V))) =
        (Finset.univ : Finset ↥A).biUnion fun x ↦ (c₂ x).1 := by
      ext e'
      simp only [mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h' ↦ h'.1,
        fun he' ↦ ⟨he', G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hE2G he'))⟩⟩
    rw [h1, h2] at hfin
    have he_mem : e ∈ ((Finset.univ : Finset ↥A).biUnion fun x ↦ (c₁ x).1) ↔
        e ∈ ((Finset.univ : Finset ↥A).biUnion fun x ↦ (c₂ x).1) := by rw [hfin]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at he_mem
    refine ⟨fun he1 ↦ ?_, fun he2 ↦ ?_⟩
    · obtain ⟨x, hx⟩ := he_mem.mp ⟨a, he1⟩
      by_cases hax : a = x
      · subst hax; exact hx
      · exact False.elim (Finset.disjoint_left.mp
          (hIa_disj a.2 x.2 (fun heq ↦ hax (Subtype.ext heq)))
          (hc1_sub a he1) (hc2_sub x hx))
    · obtain ⟨x, hx⟩ := he_mem.mpr ⟨a, he2⟩
      by_cases hax : a = x
      · subst hax; exact hx
      · exact False.elim (Finset.disjoint_left.mp
          (hIa_disj a.2 x.2 (fun heq ↦ hax (Subtype.ext heq)))
          (hc2_sub a he2) (hc1_sub x hx))
  · intro H hH
    obtain ⟨hsubG, hdeg_ge⟩ := Finset.mem_filter.mp hH
    have hHG : H ≤ G := (Finset.mem_filter.mp hsubG).2
    let choice : ∀ a : ↥A, ↥(Fam a.1) := fun a ↦
      ⟨edgeFin H ∩ Ia a.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, by
          have hdeg_eq : #(edgeFin H ∩ Ia a.1) = deg H a.1 := by
            rw [← card_incidentEdges_eq_deg H a.1]
            congr 1
            ext e
            simp only [Ia, Finset.mem_inter, Finset.mem_filter]
            exact ⟨fun ⟨heH, _, hae⟩ ↦ ⟨heH, hae⟩,
              fun ⟨heH, hae⟩ ↦ ⟨heH, edgeFin_mono hHG heH, hae⟩⟩
          rw [hdeg_eq]
          exact hdeg_ge a.1 a.2⟩⟩
    refine ⟨choice, Finset.mem_univ _, ?_⟩
    have hE_eq : ((Finset.univ : Finset ↥A).biUnion fun a ↦ (choice a).1) = edgeFin H := by
      ext e
      simp only [choice, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      refine ⟨fun ⟨_, heH, _⟩ ↦ heH, fun heH ↦ ?_⟩
      have heG : e ∈ edgeFin G := edgeFin_mono hHG heH
      rw [← hIa_union] at heG
      rcases Finset.mem_biUnion.mp heG with ⟨a, haA, hea⟩
      exact ⟨⟨a, haA⟩, heH, hea⟩
    rw [hE_eq]
    ext u w
    rw [fromEdgeSet_adj]
    refine ⟨fun ⟨he, _⟩ ↦ mem_edgeFin_iff.mp (Finset.mem_coe.mp he),
      fun hadj ↦ ⟨Finset.mem_coe.mpr (mem_edgeFin_iff.mpr hadj), H.ne_of_adj hadj⟩⟩
  · intro choice _
    let E := (Finset.univ : Finset ↥A).biUnion fun a ↦ (choice a).1
    have hEG : E ⊆ edgeFin G := by
      rw [← hIa_union]
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨a, _, hea⟩
      exact Finset.mem_biUnion.mpr
        ⟨a.1, a.2, Finset.mem_powerset.mp (Finset.mem_filter.mp (choice a).2).1 hea⟩
    have hH_fin : edgeFin (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) = E := by
      ext e
      simp only [mem_edgeFin_iff, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h ↦ h.1,
        fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))⟩⟩
    have hdisj_c : Set.PairwiseDisjoint ((Finset.univ : Finset ↥A) : Set ↥A)
        (fun a : ↥A ↦ (choice a).1) := by
      intro a _ b _ hab
      refine Finset.disjoint_of_subset_left
        (Finset.mem_powerset.mp (Finset.mem_filter.mp (choice a).2).1)
        (Finset.disjoint_of_subset_right
          (Finset.mem_powerset.mp (Finset.mem_filter.mp (choice b).2).1)
          (hIa_disj a.2 b.2 (fun h ↦ hab (Subtype.ext h))))
    have hcard_E : #E = ∑ a : ↥A, #(choice a).1 := Finset.card_biUnion hdisj_c
    have hcard_G : edgeCount G = ∑ a : ↥A, deg G a.1 := by
      rw [edgeCount_def, ← hIa_union, Finset.card_biUnion hIa_disj,
        Finset.sum_coe_sort A (fun a ↦ deg G a)]
      exact Finset.sum_congr rfl fun a _ ↦ hIa_card a
    have hdiff_E : edgeCount G - #E = ∑ a : ↥A, (deg G a.1 - #(choice a).1) := by
      have hle_a : ∀ a : ↥A, #(choice a).1 ≤ deg G a.1 := fun a ↦
        (Finset.card_le_card (Finset.mem_powerset.mp
          (Finset.mem_filter.mp (choice a).2).1)).trans_eq (hIa_card a.1)
      have hsum_add : (∑ a : ↥A, #(choice a).1) + (∑ a : ↥A, (deg G a.1 - #(choice a).1)) =
          ∑ a : ↥A, deg G a.1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ Nat.add_sub_of_le (hle_a a)
      rw [hcard_G, hcard_E]
      omega
    rw [edgeCount_def, hH_fin, hdiff_E, hcard_E, Finset.prod_mul_distrib,
      ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]

end BinomialDegreeHelpers

end Papers.arxiv_2606_11992
