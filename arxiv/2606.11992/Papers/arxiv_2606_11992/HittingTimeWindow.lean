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
public import Papers.arxiv_2606_11992.HittingWindowHelpers
public import Papers.arxiv_2606_11992.Inequalities
public import Papers.arxiv_2606_11992.RandomModels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Paths
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Hitting-Time Window and Monotonicity Transfer for `τ_2(G)` in Bipartite Dirac Graphs

This module formalizes Section 3.1 (Lemma 3.1) and Corollary 3.2 of arXiv:2606.11992v1
(*On the hitting time of
Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

1. **Hitting-time window** (Lemma 3.1): For a balanced
   bipartite graph `G` on `2n` vertices with minimum degree `δ(G) ≥ (1/2 + ε) n` (`ε > 0`), with
   high probability `p_- e(G) ≤ τ_2(G) ≤ p_+ e(G)` where `p_- = log n / n` and
   `p_+ = 2 log n / n` (established via inward integer rounding `⌈p_- e(G)⌉ ≤ τ_2(G) ≤ ⌊p_+ e(G)⌋`
   in `hitting_time_window_inward`, exact real bounds in `hitting_time_window`, and outward
   integer rounding in `hitting_time_window_nat`).
2. **Monotonicity transfer** (Corollary 3.2): Transfer of monotone
   decreasing properties from `G^+ = G_{p_+}` (`cor_monotonicity_antitone`) and monotone
   increasing properties from `G^- = G_{p_-}` (`cor_monotonicity_monotone`) to `G_{τ_2}`.

## Main declarations

* `Papers.«arxiv-2606.11992».balanced_bipartite_deg_le_and_edges`: degree bound `deg_G(v) ≤ n`
  and edge bounds `(1/2 + ε) n^2 ≤ e(G) ≤ n^2`.
* `Papers.«arxiv-2606.11992».hitting_time_window`,
  `Papers.«arxiv-2606.11992».hitting_time_window_inward`,
  `Papers.«arxiv-2606.11992».hitting_time_window_nat`:
  Lemma 3.1.
* `Papers.«arxiv-2606.11992».cor_monotonicity_antitone`,
  `Papers.«arxiv-2606.11992».cor_monotonicity_monotone`,
  `Papers.«arxiv-2606.11992».cor_monotonicity`: Corollary 3.2.

## Source correspondence

* `arxiv__1_.tex` (Section 3.1, Lemma 3.1 lines 379–403 and
  Corollary 3.2 lines 406–408).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory


section HittingTimeWindowSection

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinWindow {n : ℕ} (G : SimpleGraph (V n)) :
    MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-- Monotonicity of `minDeg` under spanning subgraphs. -/
private lemma minDeg_mono {W : Type*} [Fintype W] {H₁ H₂ : SimpleGraph W} (h : H₁ ≤ H₂) :
    minDeg H₁ ≤ minDeg H₂ := by
  classical
  by_cases hne : Nonempty W
  · obtain ⟨v, _⟩ := H₂.exists_minimal_degree_vertex
    have h1 : H₁.minDegree ≤ H₁.degree v := H₁.minDegree_le_degree v
    have h2 : H₁.degree v ≤ H₂.degree v := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun w hw ↦ ?_
      rw [mem_neighborFinset] at hw ⊢
      exact h hw
    change H₁.minDegree ≤ H₂.minDegree
    omega
  · rw [not_nonempty_iff] at hne
    simp [minDeg_eq_minDegree, SimpleGraph.minDegree]

/-- In a balanced bipartite graph `G` with parts `(A, B)` of size `n`, every vertex has degree at
most `n`, and `(1/2 + ε) n^2 ≤ e(G) ≤ n^2` under `HasBipartiteDiracMargin G n ε`. -/
theorem balanced_bipartite_deg_le_and_edges {n : ℕ} {G : SimpleGraph (V n)}
    {A B : Finset (V n)} {ε : ℝ}
    (hbal : IsBalancedBipartite G A B n) (hdirac : HasBipartiteDiracMargin G n ε) :
    (∀ v : V n, deg G v ≤ n) ∧
      ((1 / 2 + ε) * (n : ℝ) ^ 2) ≤ (edgeCount G : ℝ) ∧
      (edgeCount G : ℝ) ≤ (n : ℝ) ^ 2 := by
  classical
  have hdeg_le : ∀ v : V n, deg G v ≤ n := by
    intro v
    rw [deg_eq_degree, ← card_neighborFinset_eq_degree]
    have hv_all : v ∈ A ∨ v ∈ B := Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ v)
    rcases hv_all with hvA | hvB
    · have hsub : G.neighborFinset v ⊆ B := fun w hw ↦
        hbal.1.mem_of_mem_adj hvA ((mem_neighborFinset G v w).mp hw)
      exact (Finset.card_le_card hsub).trans_eq hbal.2.2.2
    · have hsub : G.neighborFinset v ⊆ A := fun w hw ↦
        hbal.1.mem_of_mem_adj' hvB ((mem_neighborFinset G v w).mp hw).symm
      exact (Finset.card_le_card hsub).trans_eq hbal.2.2.1
  have hec : edgeCount G = ∑ v ∈ A, deg G v := by
    have hunion : edgeFin G = A.biUnion fun v ↦ (edgeFin G).filter fun e ↦ v ∈ e := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
      obtain ⟨u, w⟩ := e
      have hadj : G.Adj u w := mem_edgeFin_iff.mp he
      have hu_all : u ∈ A ∨ u ∈ B := Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ u)
      rcases hu_all with huA | huB
      · exact ⟨u, huA, he, Sym2.mem_mk_left u w⟩
      · exact ⟨w, hbal.1.mem_of_mem_adj' huB hadj.symm, he, Sym2.mem_mk_right u w⟩
    have hdisj : Set.PairwiseDisjoint (A : Set (V n))
        (fun v ↦ (edgeFin G).filter fun e ↦ v ∈ e) := by
      intro u hu w hw huw
      change Disjoint ((edgeFin G).filter fun e ↦ u ∈ e) ((edgeFin G).filter fun e ↦ w ∈ e)
      rw [Finset.disjoint_left]
      intro e heu hew
      obtain ⟨heG, hue⟩ := Finset.mem_filter.mp heu
      obtain ⟨_, hwe⟩ := Finset.mem_filter.mp hew
      obtain ⟨a, b⟩ := e
      have hadj : G.Adj a b := mem_edgeFin_iff.mp heG
      simp only [Sym2.mem_iff] at hue hwe
      rcases hue with rfl | rfl <;> rcases hwe with rfl | rfl
      · exact huw rfl
      · exact Set.disjoint_left.mp hbal.1.disjoint hw (hbal.1.mem_of_mem_adj hu hadj)
      · exact Set.disjoint_left.mp hbal.1.disjoint hw (hbal.1.mem_of_mem_adj hu hadj.symm)
      · exact huw rfl
    rw [edgeCount, hunion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    convert card_incidentEdges_eq_deg G v
  have hsum_lb : (A.card : ℝ) * ((1 / 2 + ε) * (n : ℝ)) ≤ ∑ v ∈ A, (deg G v : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ ↦ hdirac v
  have hsum_ub : ∑ v ∈ A, deg G v ≤ n ^ 2 := by
    calc
      ∑ v ∈ A, deg G v ≤ ∑ _v ∈ A, n := Finset.sum_le_sum fun v _ ↦ hdeg_le v
      _ = #A * n := by simp
      _ = n ^ 2 := by rw [hbal.2.2.1]; ring
  refine ⟨hdeg_le, ?_, ?_⟩
  · rw [hbal.2.2.1] at hsum_lb
    rw [hec, Nat.cast_sum]
    linarith [show (n : ℝ) * ((1 / 2 + ε) * (n : ℝ)) = (1 / 2 + ε) * (n : ℝ) ^ 2 by ring]
  · rw [hec]
    exact_mod_cast hsum_ub

/-- Upper hitting-window tail: for any threshold sequence `mPlus n ≤ e(G n)` within `± 1` of
`(2 log n / n) e(G n)`, with high probability `τ_2(G_n) ≤ mPlus n`. -/
private lemma whp_tauTwo_le_upper_window (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε)
    (mPlus : ℕ → ℕ)
    (hmPlus_le : ∀ᶠ n : ℕ in atTop, mPlus n ≤ edgeCount (G n))
    (hmPlus_lb : ∀ᶠ n : ℕ in atTop,
      (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) - 1 ≤ (mPlus n : ℝ))
    (hmPlus_ub : ∀ᶠ n : ℕ in atTop,
      (mPlus n : ℝ) ≤ (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) + 1) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlus n}) := by
  have hG_edges_lb : ∀ᶠ n : ℕ in atTop, ((1 / 2 + ε) * (n : ℝ) ^ 2) ≤ (edgeCount (G n) : ℝ) := by
    filter_upwards [hbal, hdirac] with n hbn hdn
    exact (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
  have hG_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ edgeCount (G n) := by
    filter_upwards [hG_edges_lb, eventually_ge_atTop 2] with n hlb hn2
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpos_r : (0 : ℝ) < (edgeCount (G n) : ℝ) := by nlinarith
    exact Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hpos_r)
  let pPlus : ∀ n, unitInterval := fun n ↦
    ⟨min ((mPlus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  have hpPlus_eq : ∀ᶠ n : ℕ in atTop,
      (pPlus n : ℝ) = (mPlus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmPlus_le] with n hpos hle
    exact min_eq_left ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hle))
  have hGp_min2 : Whp (fun n ↦ subgraphBinomial (G n) (pPlus n))
      (fun n ↦ {H : SimpleGraph (V n) | 2 ≤ minDeg H}) := by
    have hzero : Tendsto (fun n ↦
        (subgraphBinomial (G n) (pPlus n)).real {H : SimpleGraph (V n) | ¬ (2 ≤ minDeg H)})
        atTop (nhds 0) := by
      have hdom : Tendsto (fun n : ℕ ↦ 8 * Real.log (n : ℝ) * (n : ℝ) ^ (-ε)) atTop (nhds 0) := by
        simpa [mul_assoc] using (tendsto_log_mul_rpow_neg_zero hε).const_mul (8 : ℝ)
      have herr_ev : ∀ᶠ n : ℕ in atTop, 2 * Real.log (n : ℝ) / (n : ℝ) + 2 / (n : ℝ) ≤ ε := by
        have h1 : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
          simpa using tendsto_log_div_self_zero.const_mul (2 : ℝ)
        have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hlim : Tendsto (fun n : ℕ ↦ 2 * Real.log (n : ℝ) / (n : ℝ) + 2 / (n : ℝ))
            atTop (nhds 0) := by
          simpa [mul_div_assoc] using h1.add h2
        exact (hlim.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hbal, hdirac, hG_edges_lb, hG_pos, hpPlus_eq, hmPlus_lb, hmPlus_ub,
        herr_ev, eventually_ge_atTop 10] with
        n hbn hdn hec_lb hpos hp_eq hm_lb hm_ub herr hn10
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
      have hec_pos : (0 : ℝ) < (edgeCount (G n) : ℝ) := by exact_mod_cast hpos
      have hp_lb : 2 * Real.log (n : ℝ) / (n : ℝ) - 1 / (edgeCount (G n) : ℝ) ≤ (pPlus n : ℝ) := by
        rw [hp_eq, le_div_iff₀ hec_pos]
        have h1 : 1 / (edgeCount (G n) : ℝ) * (edgeCount (G n) : ℝ) = 1 :=
          one_div_mul_cancel hec_pos.ne'
        linarith
      have hp_ub : (pPlus n : ℝ) ≤
          2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (edgeCount (G n) : ℝ) := by
        rw [hp_eq, div_le_iff₀ hec_pos]
        have h1 : 1 / (edgeCount (G n) : ℝ) * (edgeCount (G n) : ℝ) = 1 :=
          one_div_mul_cancel hec_pos.ne'
        linarith
      let dMin : ℕ := Nat.ceil ((1 / 2 + ε) * (n : ℝ))
      have hdMin_pos : 1 ≤ dMin :=
        Nat.ceil_pos.mpr (show (0 : ℝ) < (1 / 2 + ε) * (n : ℝ) by positivity)
      have hdeg_ge : ∀ v : V n, dMin ≤ deg (G n) v := fun v ↦ Nat.ceil_le.mpr (hdn v)
      have hunion_sub : {H : SimpleGraph (V n) | ¬ (2 ≤ minDeg H)} ⊆
          ⋃ v ∈ (Finset.univ : Finset (V n)), {H : SimpleGraph (V n) | deg H v ≤ 1} := by
        intro H hH; classical
        simp only [Set.mem_ofPred_eq, not_le] at hH
        have : Nonempty (V n) := by rw [← Fintype.card_pos_iff, hbn.card_eq]; omega
        obtain ⟨v, _⟩ := H.exists_minimal_degree_vertex
        have hmin_le : H.minDegree ≤ H.degree v := H.minDegree_le_degree v
        change H.minDegree < 2 at hH
        exact Set.mem_biUnion (Finset.mem_univ v) (by change H.degree v ≤ 1; omega)
      have : Countable (V n) := inferInstance
      have _ := isProbabilityMeasure_subgraphBinomial (G n) (pPlus n)
      have hub : (subgraphBinomial (G n) (pPlus n)).real {H | ¬ (2 ≤ minDeg H)} ≤
          (2 * (n : ℝ)) * (Bin(dMin, pPlus n)).real (Set.Iic 1) :=
        calc
          (subgraphBinomial (G n) (pPlus n)).real {H | ¬ (2 ≤ minDeg H)}
              ≤ (subgraphBinomial (G n) (pPlus n)).real
                  (⋃ v ∈ (Finset.univ : Finset (V n)), {H | deg H v ≤ 1}) :=
                measureReal_mono hunion_sub (measure_ne_top _ _)
          _ ≤ ∑ v ∈ (Finset.univ : Finset (V n)),
                (subgraphBinomial (G n) (pPlus n)).real {H | deg H v ≤ 1} :=
              measureReal_biUnion_finset_le _ _
          _ = ∑ v ∈ (Finset.univ : Finset (V n)),
                (Bin(deg (G n) v, pPlus n)).real (Set.Iic 1) :=
              Finset.sum_congr rfl fun v _ ↦ subgraphBinomial_deg_le_real_eq (G n) (pPlus n) v 1
          _ ≤ ∑ _v ∈ (Finset.univ : Finset (V n)), (Bin(dMin, pPlus n)).real (Set.Iic 1) :=
              Finset.sum_le_sum fun v _ ↦ binomial_real_Iic_one_anti (pPlus n) (hdeg_ge v)
          _ = (2 * (n : ℝ)) * (Bin(dMin, pPlus n)).real (Set.Iic 1) := by
              rw [Finset.sum_const, Finset.card_univ, hbn.card_eq, nsmul_eq_mul, Nat.cast_mul,
                Nat.cast_ofNat]
      have hdMin_le_n : (dMin : ℝ) ≤ (n : ℝ) := by
        obtain ⟨a, _⟩ := Finset.card_pos.mp (by rw [hbn.2.2.1]; omega : 0 < #(A n))
        exact_mod_cast (hdeg_ge a).trans ((balanced_bipartite_deg_le_and_edges hbn hdn).1 a)
      have hec_half : (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ (edgeCount (G n) : ℝ) := by
        nlinarith [sq_nonneg (n : ℝ)]
      have hec_ge_n : (n : ℝ) ≤ (edgeCount (G n) : ℝ) := by nlinarith
      let r : ℝ := 2 * Real.log (n : ℝ) / (n : ℝ) - 1 / (edgeCount (G n) : ℝ)
      have hr_nn : 0 ≤ r := by
        have h1 : 1 / (edgeCount (G n) : ℝ) ≤ 1 / (n : ℝ) :=
          one_div_le_one_div_of_le hn_pos hec_ge_n
        have h2 : 1 / (n : ℝ) ≤ 2 * Real.log (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
        dsimp only [r]; linarith
      have hbin_ub : (Bin(dMin, pPlus n)).real (Set.Iic 1) ≤
          (4 * Real.log (n : ℝ)) * Real.exp (-r * ((1 / 2 + ε) * (n : ℝ) - 1)) := by
        rw [binomial_real_Iic_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
          Nat.choose_one_right, pow_one, one_mul]
        have hp0 : (0 : ℝ) ≤ (pPlus n : ℝ) := (pPlus n).2.1
        have hp1 : (pPlus n : ℝ) ≤ 1 := (pPlus n).2.2
        have h1mp_nonneg : 0 ≤ 1 - (pPlus n : ℝ) := by linarith
        have h1mp_le_exp : 1 - (pPlus n : ℝ) ≤ Real.exp (-r) :=
          (one_sub_le_exp_neg (pPlus n : ℝ)).trans
            (Real.exp_le_exp.mpr (by dsimp only [r]; linarith))
        have hpow1 : (1 - (pPlus n : ℝ)) ^ (dMin - 1) ≤
            Real.exp (-r * ((1 / 2 + ε) * (n : ℝ) - 1)) := by
          calc
            (1 - (pPlus n : ℝ)) ^ (dMin - 1)
                ≤ (Real.exp (-r)) ^ (dMin - 1) := pow_le_pow_left₀ h1mp_nonneg h1mp_le_exp _
            _ = Real.exp (-r * ((dMin - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
            _ ≤ Real.exp (-r * ((1 / 2 + ε) * (n : ℝ) - 1)) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hd_ge : (1 / 2 + ε) * (n : ℝ) - 1 ≤ ((dMin - 1 : ℕ) : ℝ) := by
                    rw [Nat.cast_sub hdMin_pos, Nat.cast_one]
                    linarith [Nat.le_ceil ((1 / 2 + ε) * (n : ℝ))]
                  nlinarith
        have hpow0 : (1 - (pPlus n : ℝ)) ^ dMin ≤
            Real.exp (-r * ((1 / 2 + ε) * (n : ℝ) - 1)) := by
          have hle_prev : (1 - (pPlus n : ℝ)) ^ dMin ≤ (1 - (pPlus n : ℝ)) ^ (dMin - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hdMin_pos, pow_succ]
            nlinarith [pow_nonneg h1mp_nonneg (dMin - 1)]
          exact hle_prev.trans hpow1
        have hd_mul_p : (dMin : ℝ) * (pPlus n : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 :=
          calc
            (dMin : ℝ) * (pPlus n : ℝ)
                ≤ (n : ℝ) * (2 * Real.log (n : ℝ) / (n : ℝ) + 1 / (edgeCount (G n) : ℝ)) :=
                  mul_le_mul hdMin_le_n hp_ub hp0 (by positivity)
            _ = 2 * Real.log (n : ℝ) + (n : ℝ) / (edgeCount (G n) : ℝ) := by
                  rw [mul_add, mul_div_cancel₀ _ hn_pos.ne', mul_one_div]
            _ ≤ 2 * Real.log (n : ℝ) + 1 := by linarith [(div_le_one hec_pos).mpr hec_ge_n]
        calc
          (1 - (pPlus n : ℝ)) ^ dMin +
              (dMin : ℝ) * (pPlus n : ℝ) * (1 - (pPlus n : ℝ)) ^ (dMin - 1)
              ≤ (1 + (dMin : ℝ) * (pPlus n : ℝ)) *
                  Real.exp (-r * ((1 / 2 + ε) * (n : ℝ) - 1)) := by
                nlinarith [Real.exp_pos (-r * ((1 / 2 + ε) * (n : ℝ) - 1)),
                  mul_nonneg (Nat.cast_nonneg dMin) hp0]
          _ ≤ (4 * Real.log (n : ℝ)) * Real.exp (-r * ((1 / 2 + ε) * (n : ℝ) - 1)) := by
                gcongr; linarith
      have hexp_ub : Real.exp (-r * ((1 / 2 + ε) * (n : ℝ) - 1)) ≤ (n : ℝ) ^ (-1 - ε) := by
        have hrem_le : ((1 / 2 + ε) * (n : ℝ) - 1) / (edgeCount (G n) : ℝ) ≤ 2 / (n : ℝ) := by
          have h1 : (1 / 2 + ε) * (n : ℝ) - 1 ≤ (dMin : ℝ) := by
            linarith [Nat.le_ceil ((1 / 2 + ε) * (n : ℝ))]
          have h2 : ((1 / 2 + ε) * (n : ℝ) - 1) / (edgeCount (G n) : ℝ) ≤
              (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ 2) :=
            div_le_div₀ (by linarith [show (0 : ℝ) < (1 / 2 + ε) * (n : ℝ) by positivity,
              show (1 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) by linarith])
              (h1.trans hdMin_le_n) (by positivity) hec_half
          have h3 : (n : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ 2) = 2 / (n : ℝ) := by
            field_simp [hn_pos.ne']
          linarith
        have hexp_split : -r * ((1 / 2 + ε) * (n : ℝ) - 1) =
            -(1 + 2 * ε) * Real.log (n : ℝ) + 2 * Real.log (n : ℝ) / (n : ℝ) +
              ((1 / 2 + ε) * (n : ℝ) - 1) / (edgeCount (G n) : ℝ) := by
          dsimp only [r]; field_simp [hn_pos.ne', hec_pos.ne']; ring
        have herr_log : 2 * Real.log (n : ℝ) / (n : ℝ) + 2 / (n : ℝ) ≤ ε * Real.log (n : ℝ) := by
          nlinarith [hlog_ge1, hε]
        rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-1 - ε)]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        (subgraphBinomial (G n) (pPlus n)).real {H | ¬ (2 ≤ minDeg H)}
            ≤ (2 * (n : ℝ)) * (Bin(dMin, pPlus n)).real (Set.Iic 1) := hub
        _ ≤ (2 * (n : ℝ)) * ((4 * Real.log (n : ℝ)) * (n : ℝ) ^ (-1 - ε)) := by
              gcongr; exact hbin_ub.trans (mul_le_mul_of_nonneg_left hexp_ub (by positivity))
        _ = 8 * Real.log (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-1 - ε)) := by ring
        _ = 8 * Real.log (n : ℝ) * (n : ℝ) ^ (-ε) := by
              congr 1; conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]; congr 1; ring
    have _ := fun n ↦ isProbabilityMeasure_subgraphBinomial (G n) (pPlus n)
    have hcompl : Tendsto (fun n ↦
        1 - (subgraphBinomial (G n) (pPlus n)).real {H : SimpleGraph (V n) | ¬ (2 ≤ minDeg H)})
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hzero
    rw [sub_zero] at hcompl
    refine hcompl.congr' ?_
    filter_upwards with n
    have : Countable (V n) := inferInstance
    have hadd := measureReal_add_measureReal_compl
      (μ := subgraphBinomial (G n) (pPlus n)) (s := {H : SimpleGraph (V n) | 2 ≤ minDeg H})
      (Set.toFinite _).measurableSet
    rw [probReal_univ] at hadd
    change (subgraphBinomial (G n) (pPlus n)).real {H | 2 ≤ minDeg H} +
      (subgraphBinomial (G n) (pPlus n)).real {H | ¬ (2 ≤ minDeg H)} = 1 at hadd
    linarith
  have hGm_min2 : Whp (fun n ↦ subgraphUniform (G n) (mPlus n))
      (fun n ↦ {H : SimpleGraph (V n) | 2 ≤ minDeg H}) :=
    whp_uniform_of_whp_binomial G (fun _ H ↦ 2 ≤ minDeg H)
      (fun _ _ _ h12 hmin1 ↦ hmin1.trans (minDeg_mono h12)) mPlus hG_pos hmPlus_le hGp_min2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGm_min2 tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hmPlus_le] with n hm_le
  have : Countable (V n) := inferInstance
  have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
  have hmap := map_edgeOrderMeasure_processGraph (G n) hm_le
  have hmeas : (subgraphUniform (G n) (mPlus n)).real {H : SimpleGraph (V n) | 2 ≤ minDeg H} =
      (edgeOrderMeasure (G n)).real
        {σ : Equiv.Perm (edgeFin (G n)) | 2 ≤ minDeg (processGraph (G n) σ (mPlus n))} := by
    rw [← hmap, measureReal_def,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet, ← measureReal_def]
    rfl
  rw [hmeas]
  refine measureReal_mono (fun σ h2 ↦ ?_) (measure_ne_top _ _)
  let decP : DecidablePred (fun t ↦ t ≤ edgeCount (G n) ∧
      (fun H ↦ 2 ≤ minDeg H) (processGraph (G n) σ t)) :=
    fun a ↦ @instDecidableAnd _ _ (a.decLe _) (Classical.propDecidable _)
  simp only [Set.mem_ofPred_eq, tauTwo_def, hittingTime_def] at h2 ⊢
  split_ifs with hex
  · exact @Nat.find_le _ _ decP hex ⟨hm_le, h2⟩
  · exact (hex ⟨mPlus n, hm_le, h2⟩).elim

/-- Lower hitting-window tail: for any threshold sequence `mMinus n ≤ e(G n)` within `± 1` of
`(log n / n) e(G n)`, with high probability `mMinus n ≤ τ_2(G_n)`. -/
private lemma whp_lower_window_le_tauTwo (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε)
    (mMinus : ℕ → ℕ)
    (hmMinus_le : ∀ᶠ n : ℕ in atTop, mMinus n ≤ edgeCount (G n))
    (hmMinus_lb : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) - 1 ≤ (mMinus n : ℝ))
    (hmMinus_ub : ∀ᶠ n : ℕ in atTop,
      (mMinus n : ℝ) ≤ (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) + 1) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | mMinus n ≤ tauTwo (G n) σ}) := by
  have hG_edges_lb : ∀ᶠ n : ℕ in atTop, ((1 / 2 + ε) * (n : ℝ) ^ 2) ≤ (edgeCount (G n) : ℝ) := by
    filter_upwards [hbal, hdirac] with n hbn hdn
    exact (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
  have hG_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ edgeCount (G n) := by
    filter_upwards [hG_edges_lb, eventually_ge_atTop 2] with n hlb hn2
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpos_r : (0 : ℝ) < (edgeCount (G n) : ℝ) := by nlinarith
    exact Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hpos_r)
  let pMinus : ∀ n, unitInterval := fun n ↦
    ⟨min ((mMinus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  have hpMinus_eq : ∀ᶠ n : ℕ in atTop,
      (pMinus n : ℝ) = (mMinus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmMinus_le] with n hpos hle
    exact min_eq_left ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hle))
  have hGp_antitone : Whp (fun n ↦ subgraphBinomial (G n) (pMinus n))
      (fun n ↦ {H : SimpleGraph (V n) | ¬ (2 ≤ minDeg H)}) := by
    have hbad_zero : Tendsto (fun n ↦
        (subgraphBinomial (G n) (pMinus n)).real {H : SimpleGraph (V n) | 2 ≤ minDeg H})
        atTop (nhds 0) := by
      have hdom : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (nhds 0) := by
        have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹) atTop (nhds 0) :=
          ((_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
            tendsto_natCast_atTop_atTop).inv_tendsto_atTop
        exact (tendsto_congr fun n ↦
          (Real.rpow_neg (Nat.cast_nonneg n) (1 / 8 : ℝ)).symm).mp hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hbal, hdirac, hG_edges_lb, hG_pos, hpMinus_eq, hmMinus_lb, hmMinus_ub,
        one_sub_log_div_pow_ge_half_inv, eventually_ge_atTop 10] with
        n hbn hdn hec_lb hpos hp_eq hm_lb hm_ub hpow_lb hn10
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      have hec_pos : (0 : ℝ) < (edgeCount (G n) : ℝ) := by exact_mod_cast hpos
      have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
        rw [← Real.log_exp 2]
        refine Real.log_le_log (Real.exp_pos 2) ?_
        have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have : Countable (V n) := inferInstance
      have _ := isProbabilityMeasure_subgraphBinomial (G n) (pMinus n)
      have hsub_left : {H : SimpleGraph (V n) | 2 ≤ minDeg H} ⊆
          {H : SimpleGraph (V n) | ∀ a ∈ A n, 2 ≤ deg H a} := fun H hmin a _ ↦ by
        classical
        have hle : H.minDegree ≤ H.degree a := H.minDegree_le_degree a
        change 2 ≤ H.minDegree at hmin; change 2 ≤ H.degree a; omega
      let qn : ℝ := (Bin(n, pMinus n)).real (Set.Iic 1)
      have hdeg_le_n := (balanced_bipartite_deg_le_and_edges hbn hdn).1
      have hqn_le1 : qn ≤ 1 := by
        have _ := (inferInstance : IsProbabilityMeasure (Bin(n, pMinus n)))
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
      have hprod_le : (subgraphBinomial (G n) (pMinus n)).real
          {H : SimpleGraph (V n) | 2 ≤ minDeg H} ≤ (1 - qn) ^ n := by
        calc
          (subgraphBinomial (G n) (pMinus n)).real {H | 2 ≤ minDeg H}
              ≤ (subgraphBinomial (G n) (pMinus n)).real {H | ∀ a ∈ A n, 2 ≤ deg H a} :=
                measureReal_mono hsub_left (measure_ne_top _ _)
          _ = ∏ a ∈ A n, (1 - (Bin(deg (G n) a, pMinus n)).real (Set.Iic 1)) :=
                subgraphBinomial_all_left_deg_ge_two_real_eq_prod hbn (pMinus n)
          _ ≤ ∏ _a ∈ A n, (1 - qn) := by
                have hprod_aux : ∀ s : Finset (V n),
                    (∀ a ∈ s, 0 ≤ 1 - (Bin(deg (G n) a, pMinus n)).real (Set.Iic 1)) →
                    (∀ a ∈ s, 1 - (Bin(deg (G n) a, pMinus n)).real (Set.Iic 1) ≤ 1 - qn) →
                    ∏ a ∈ s, (1 - (Bin(deg (G n) a, pMinus n)).real (Set.Iic 1)) ≤
                      ∏ _a ∈ s, (1 - qn) := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => intros; simp
                  | @insert a s ha ih =>
                    intro h0 hle
                    rw [Finset.prod_insert ha, Finset.prod_insert ha]
                    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
                      (ih (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
                        (fun b hb ↦ hle b (Finset.mem_insert_of_mem hb)))
                      (Finset.prod_nonneg fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
                      (sub_nonneg.mpr hqn_le1)
                refine hprod_aux (A n) (fun a _ ↦ ?_) (fun a _ ↦ ?_)
                · have _ := (inferInstance : IsProbabilityMeasure (Bin(deg (G n) a, pMinus n)))
                  have hle1 : (Bin(deg (G n) a, pMinus n)).real (Set.Iic 1) ≤ 1 :=
                    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
                      probReal_univ
                  linarith
                · linarith [binomial_real_Iic_one_anti (pMinus n) (hdeg_le_n a)]
          _ = (1 - qn) ^ n := by rw [Finset.prod_const, hbn.2.2.1]
      have hp_ub : (pMinus n : ℝ) ≤
          Real.log (n : ℝ) / (n : ℝ) + 1 / (edgeCount (G n) : ℝ) := by
        rw [hp_eq, div_le_iff₀ hec_pos]
        have h1 : 1 / (edgeCount (G n) : ℝ) * (edgeCount (G n) : ℝ) = 1 :=
          one_div_mul_cancel hec_pos.ne'
        linarith
      have hp_lb : Real.log (n : ℝ) / (n : ℝ) - 1 / (edgeCount (G n) : ℝ) ≤ (pMinus n : ℝ) := by
        rw [hp_eq, le_div_iff₀ hec_pos]
        have h1 : 1 / (edgeCount (G n) : ℝ) * (edgeCount (G n) : ℝ) = 1 :=
          one_div_mul_cancel hec_pos.ne'
        linarith
      have hec_half : (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ (edgeCount (G n) : ℝ) := by
        nlinarith [sq_nonneg (n : ℝ)]
      have hec_ge_n : (n : ℝ) ≤ (edgeCount (G n) : ℝ) := by nlinarith
      have hnqn_lb : (1 / 8 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * qn := by
        have hqn_ge_term : (n : ℝ) * (pMinus n : ℝ) * (1 - (pMinus n : ℝ)) ^ (n - 1) ≤ qn := by
          dsimp only [qn]
          rw [binomial_real_Iic_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
            Nat.choose_one_right, pow_one, one_mul]
          linarith [pow_nonneg (by linarith [(pMinus n).2.2] : 0 ≤ 1 - (pMinus n : ℝ)) n]
        set x : ℝ := Real.log (n : ℝ) / (n : ℝ)
        set y : ℝ := 2 / (n : ℝ) ^ 2
        have hy_le_quarter : y ≤ 1 / 4 := by
          have hn2_ge : (8 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          dsimp only [y]
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hx_le : x ≤ 1 / 2 := by
          have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / 2 := by
            have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
              calc
                Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ (2 : ℕ)) := by
                  rw [Real.sq_sqrt (by positivity)]
                _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
            have hlin := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
            have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 4 + 1 := by
              nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity),
                sq_nonneg ((n : ℝ) / 4 - 1)]
            linarith
          exact (div_le_iff₀ hn_pos).mpr (by linarith)
        have hy_nn : 0 ≤ y := by positivity
        have hy_le : 1 / (edgeCount (G n) : ℝ) ≤ y := by
          have h1 : 1 / (edgeCount (G n) : ℝ) ≤ 1 / ((1 / 2 : ℝ) * (n : ℝ) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) hec_half
          have h2 : 1 / ((1 / 2 : ℝ) * (n : ℝ) ^ 2) = y := by dsimp only [y]; ring
          linarith
        have h1mp_ge : (1 / 4 : ℝ) * (n : ℝ)⁻¹ ≤ (1 - (pMinus n : ℝ)) ^ (n - 1) := by
          have h1mx_nn : 0 ≤ 1 - x := by linarith
          have h1m2y_nn : 0 ≤ 1 - 2 * y := by linarith
          have hprod_ge : (1 - x) * (1 - 2 * y) ≤ 1 - (pMinus n : ℝ) := by
            have h1 : (1 - x) * (1 - 2 * y) = 1 - x - y - (1 - 2 * x) * y := by ring
            have h2 : 0 ≤ (1 - 2 * x) * y := mul_nonneg (by linarith) hy_nn
            linarith
          have hpow_ge : (1 - x) ^ n * (1 - 2 * y) ^ n ≤ (1 - (pMinus n : ℝ)) ^ (n - 1) := by
            calc
              (1 - x) ^ n * (1 - 2 * y) ^ n = ((1 - x) * (1 - 2 * y)) ^ n := (mul_pow _ _ n).symm
              _ ≤ (1 - (pMinus n : ℝ)) ^ n :=
                    pow_le_pow_left₀ (mul_nonneg h1mx_nn h1m2y_nn) hprod_ge n
              _ ≤ (1 - (pMinus n : ℝ)) ^ (n - 1) := by
                    conv_lhs => arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
                    rw [pow_succ]
                    nlinarith [pow_nonneg (by linarith [(pMinus n).2.2] :
                      0 ≤ 1 - (pMinus n : ℝ)) (n - 1), (pMinus n).2.1]
          have hbern : (1 / 2 : ℝ) ≤ (1 - 2 * y) ^ n := by
            have hbern_aux : ∀ k : ℕ, 1 - (k : ℝ) * (2 * y) ≤ (1 - 2 * y) ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ m ih =>
                rw [pow_succ]
                have hnonneg_prod : 0 ≤ (m : ℝ) * (2 * y) ^ 2 := by positivity
                calc
                  1 - ((m + 1 : ℕ) : ℝ) * (2 * y)
                      = (1 - (m : ℝ) * (2 * y)) * (1 - 2 * y) - (m : ℝ) * (2 * y) ^ 2 := by
                        push_cast; ring
                  _ ≤ (1 - (m : ℝ) * (2 * y)) * (1 - 2 * y) := by linarith
                  _ ≤ (1 - 2 * y) ^ m * (1 - 2 * y) :=
                        mul_le_mul_of_nonneg_right ih h1m2y_nn
            have hny : (n : ℝ) * (2 * y) ≤ 1 / 2 := by
              dsimp only [y]; field_simp [hn_pos.ne']; linarith
            linarith [hbern_aux n]
          have h1mx_pow : (1 / 2 : ℝ) * (n : ℝ)⁻¹ ≤ (1 - x) ^ n := hpow_lb
          calc
            (1 / 4 : ℝ) * (n : ℝ)⁻¹ = ((1 / 2 : ℝ) * (n : ℝ)⁻¹) * (1 / 2 : ℝ) := by ring
            _ ≤ (1 - x) ^ n * (1 - 2 * y) ^ n :=
                  mul_le_mul h1mx_pow hbern (by norm_num) (pow_nonneg h1mx_nn n)
            _ ≤ (1 - (pMinus n : ℝ)) ^ (n - 1) := hpow_ge
        have hnp_lb : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (pMinus n : ℝ) := by
          have hinv_le : 1 / (edgeCount (G n) : ℝ) ≤ 1 / (n : ℝ) :=
            one_div_le_one_div_of_le hn_pos hec_ge_n
          calc
            (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) - 1 := by linarith
            _ = (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ) - 1 / (n : ℝ)) := by
                  rw [mul_sub, mul_div_cancel₀ _ hn_pos.ne', mul_one_div_cancel hn_pos.ne']
            _ ≤ (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ) - 1 / (edgeCount (G n) : ℝ)) := by gcongr
            _ ≤ (n : ℝ) * (pMinus n : ℝ) := by gcongr
        calc
          (1 / 8 : ℝ) * Real.log (n : ℝ)
              = (n : ℝ) * ((1 / 2 : ℝ) * Real.log (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ)⁻¹)) := by
                field_simp; ring
          _ ≤ (n : ℝ) * ((n : ℝ) * (pMinus n : ℝ) * (1 - (pMinus n : ℝ)) ^ (n - 1)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hnp_lb h1mp_ge (by positivity) (by positivity)) (by positivity)
          _ ≤ (n : ℝ) * qn := mul_le_mul_of_nonneg_left hqn_ge_term (by positivity)
      calc
        (subgraphBinomial (G n) (pMinus n)).real {H | 2 ≤ minDeg H}
            ≤ (1 - qn) ^ n := hprod_le
        _ ≤ (Real.exp (-qn)) ^ n :=
              pow_le_pow_left₀ (sub_nonneg.mpr hqn_le1) (one_sub_le_exp_neg qn) n
        _ = Real.exp (-(n : ℝ) * qn) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(1 / 8 : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (n : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    have _ := fun n ↦ isProbabilityMeasure_subgraphBinomial (G n) (pMinus n)
    have hcompl : Tendsto (fun n ↦
        1 - (subgraphBinomial (G n) (pMinus n)).real {H : SimpleGraph (V n) | 2 ≤ minDeg H})
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hbad_zero
    rw [sub_zero] at hcompl
    refine hcompl.congr' ?_
    filter_upwards with n
    have : Countable (V n) := inferInstance
    have hadd := measureReal_add_measureReal_compl
      (μ := subgraphBinomial (G n) (pMinus n)) (s := {H : SimpleGraph (V n) | 2 ≤ minDeg H})
      (Set.toFinite _).measurableSet
    rw [probReal_univ] at hadd
    change (subgraphBinomial (G n) (pMinus n)).real {H | 2 ≤ minDeg H} +
      (subgraphBinomial (G n) (pMinus n)).real {H | ¬ (2 ≤ minDeg H)} = 1 at hadd
    linarith
  have hGm_anti : Whp (fun n ↦ subgraphUniform (G n) (mMinus n))
      (fun n ↦ {H : SimpleGraph (V n) | ¬ (2 ≤ minDeg H)}) :=
    whp_uniform_of_whp_binomial_antitone G (fun _ H ↦ ¬ (2 ≤ minDeg H))
      (fun _ _ _ h12 hnot2 hmin1 ↦ hnot2 (hmin1.trans (minDeg_mono h12)))
      mMinus hG_pos hmMinus_le hGp_antitone
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGm_anti tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hmMinus_le] with n hm_le
  have : Countable (V n) := inferInstance
  have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
  have hmap := map_edgeOrderMeasure_processGraph (G n) hm_le
  have hmeas : (subgraphUniform (G n) (mMinus n)).real {H : SimpleGraph (V n) | ¬ (2 ≤ minDeg H)} =
      (edgeOrderMeasure (G n)).real
        {σ : Equiv.Perm (edgeFin (G n)) | ¬ (2 ≤ minDeg (processGraph (G n) σ (mMinus n)))} := by
    rw [← hmap, measureReal_def,
      Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet, ← measureReal_def]
    rfl
  rw [hmeas]
  refine measureReal_mono (fun σ hnot2 ↦ ?_) (measure_ne_top _ _)
  let decP : DecidablePred (fun t ↦ t ≤ edgeCount (G n) ∧
      (fun H ↦ 2 ≤ minDeg H) (processGraph (G n) σ t)) :=
    fun a ↦ @instDecidableAnd _ _ (a.decLe _) (Classical.propDecidable _)
  simp only [Set.mem_ofPred_eq, tauTwo_def, hittingTime_def] at hnot2 ⊢
  split_ifs with hex
  · by_contra hlt; push Not at hlt
    exact hnot2 ((@Nat.find_spec _ decP hex).2.trans
      (minDeg_mono (processGraph_mono (G n) σ hlt.le)))
  · exact hm_le

omit [∀ n, DecidableEq (V n)] in
private lemma combine_window_whp (G : ∀ n, SimpleGraph (V n)) (mMinus mPlus : ℕ → ℕ)
    (hlo : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | mMinus n ≤ tauTwo (G n) σ}))
    (hhi : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlus n})) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        mMinus n ≤ tauTwo (G n) σ ∧ tauTwo (G n) σ ≤ mPlus n}) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n ↦
      (edgeOrderMeasure (G n)).real {σ | mMinus n ≤ tauTwo (G n) σ} +
      (edgeOrderMeasure (G n)).real {σ | tauTwo (G n) σ ≤ mPlus n} - 1)
    ?_ tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  · have := (hlo.add hhi).sub_const (1 : ℝ); norm_num at this; exact this
  · filter_upwards with n
    have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
    have hadd := measureReal_inter_add_sdiff (μ := edgeOrderMeasure (G n))
      (s := {σ : Equiv.Perm (edgeFin (G n)) | mMinus n ≤ tauTwo (G n) σ})
      (t := {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlus n})
      (Set.toFinite _).measurableSet
    have hdiff_le : (edgeOrderMeasure (G n)).real
        ({σ : Equiv.Perm (edgeFin (G n)) | mMinus n ≤ tauTwo (G n) σ} \
          {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlus n}) ≤
        (edgeOrderMeasure (G n)).real
          ({σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlus n}ᶜ) :=
      measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
    have hcompl := measureReal_add_measureReal_compl (μ := edgeOrderMeasure (G n))
      (s := {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlus n})
      (Set.toFinite _).measurableSet
    rw [probReal_univ] at hcompl
    have hinter_eq : ({σ : Equiv.Perm (edgeFin (G n)) | mMinus n ≤ tauTwo (G n) σ} ∩
        {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlus n}) =
        {σ : Equiv.Perm (edgeFin (G n)) | mMinus n ≤ tauTwo (G n) σ ∧ tauTwo (G n) σ ≤ mPlus n} :=
      rfl
    rw [← hinter_eq]
    linarith

private lemma eventually_edgeCount_pos (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ edgeCount (G n) := by
  filter_upwards [hbal, hdirac, eventually_ge_atTop 2] with n hbn hdn hn2
  have hlb := (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpos_r : (0 : ℝ) < (edgeCount (G n) : ℝ) := by nlinarith
  exact Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hpos_r)

omit [∀ n, DecidableEq (V n)] in
private lemma eventually_floor_mul_log_div_le (G : ∀ n, SimpleGraph (V n))
    (hG_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ edgeCount (G n)) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Nat.floor ((c * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤
        edgeCount (G n) := by
  have hlim : Tendsto (fun n : ℕ ↦ c * Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa [mul_div_assoc] using tendsto_log_div_self_zero.const_mul c
  filter_upwards [hG_pos, hlim.eventually (gt_mem_nhds zero_lt_one)] with n _ hc_lt
  exact Nat.floor_le_of_le (by nlinarith [show (0 : ℝ) ≤ (edgeCount (G n) : ℝ) by positivity])

omit [∀ n, DecidableEq (V n)] in
private lemma eventually_ceil_mul_log_div_le (G : ∀ n, SimpleGraph (V n))
    (hG_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ edgeCount (G n)) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Nat.ceil ((c * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤
        edgeCount (G n) := by
  have hlim : Tendsto (fun n : ℕ ↦ c * Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa [mul_div_assoc] using tendsto_log_div_self_zero.const_mul c
  filter_upwards [hG_pos, hlim.eventually (gt_mem_nhds zero_lt_one)] with n _ hc_lt
  exact Nat.ceil_le.mpr (by nlinarith [show (0 : ℝ) ≤ (edgeCount (G n) : ℝ) by positivity])

/-- **Lemma 3.1 (outward integer rounding)**:
With high probability `⌊p_- e(G_n)⌋ ≤ τ_2(G_n) ≤ ⌈p_+ e(G_n)⌉`, where
`p_- = log n / n` and `p_+ = 2 log n / n`. -/
theorem hitting_time_window_nat (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤ tauTwo (G n) σ ∧
        tauTwo (G n) σ ≤
          Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))}) := by
  let mMinus : ℕ → ℕ := fun n ↦
    Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let mPlus : ℕ → ℕ := fun n ↦
    Nat.ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  have hG_pos := eventually_edgeCount_pos G A B hε hbal hdirac
  have hmMinus_le : ∀ᶠ n : ℕ in atTop, mMinus n ≤ edgeCount (G n) := by
    simpa [mMinus] using eventually_floor_mul_log_div_le G hG_pos 1
  have hmPlus_le : ∀ᶠ n : ℕ in atTop, mPlus n ≤ edgeCount (G n) := by
    simpa [mPlus] using eventually_ceil_mul_log_div_le G hG_pos 2
  refine combine_window_whp G mMinus mPlus ?_ ?_
  · refine whp_lower_window_le_tauTwo G A B hε hbal hdirac mMinus hmMinus_le ?_ ?_
    · filter_upwards with n
      linarith [Nat.sub_one_lt_floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))]
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      linarith [Nat.floor_le (show 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) by
        positivity)]
  · refine whp_tauTwo_le_upper_window G A B hε hbal hdirac mPlus hmPlus_le ?_ ?_
    · filter_upwards with n
      linarith [Nat.le_ceil ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))]
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      linarith [Nat.ceil_lt_add_one
        (show 0 ≤ (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) by positivity)]

/-- **Lemma 3.1 (inward integer rounding)**:
With high probability `⌈p_- e(G_n)⌉ ≤ τ_2(G_n) ≤ ⌊p_+ e(G_n)⌋`, where
`p_- = log n / n` and `p_+ = 2 log n / n`. -/
theorem hitting_time_window_inward (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        Nat.ceil ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)) ≤ tauTwo (G n) σ ∧
        tauTwo (G n) σ ≤
          Nat.floor ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))}) := by
  let mMinus : ℕ → ℕ := fun n ↦
    Nat.ceil ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let mPlus : ℕ → ℕ := fun n ↦
    Nat.floor ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  have hG_pos := eventually_edgeCount_pos G A B hε hbal hdirac
  have hmMinus_le : ∀ᶠ n : ℕ in atTop, mMinus n ≤ edgeCount (G n) := by
    simpa [mMinus] using eventually_ceil_mul_log_div_le G hG_pos 1
  have hmPlus_le : ∀ᶠ n : ℕ in atTop, mPlus n ≤ edgeCount (G n) := by
    simpa [mPlus] using eventually_floor_mul_log_div_le G hG_pos 2
  refine combine_window_whp G mMinus mPlus ?_ ?_
  · refine whp_lower_window_le_tauTwo G A B hε hbal hdirac mMinus hmMinus_le ?_ ?_
    · filter_upwards with n
      linarith [Nat.le_ceil ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))]
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      linarith [Nat.ceil_lt_add_one
        (show 0 ≤ (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) by positivity)]
  · refine whp_tauTwo_le_upper_window G A B hε hbal hdirac mPlus hmPlus_le ?_ ?_
    · filter_upwards with n
      linarith [Nat.sub_one_lt_floor ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))]
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      linarith [Nat.floor_le
        (show 0 ≤ (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) by positivity)]

/-- **Lemma 3.1**:
For a balanced bipartite graph sequence `G_n` on `2n` vertices with `δ(G_n) ≥ (1/2 + ε) n`
(`ε > 0`), with high probability `p_- e(G_n) ≤ τ_2(G_n) ≤ p_+ e(G_n)`, where
`p_- = log n / n` and `p_+ = 2 log n / n`. -/
theorem hitting_time_window (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        (Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ) ≤ (tauTwo (G n) σ : ℝ) ∧
        (tauTwo (G n) σ : ℝ) ≤ (2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ)}) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hitting_time_window_inward G A B hε hbal hdirac) tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge
  refine measureReal_mono (fun σ ⟨ha, hb⟩ ↦ ⟨?_, ?_⟩) (measure_ne_top _ _)
  · exact (Nat.le_ceil _).trans (by exact_mod_cast ha)
  · exact (show (tauTwo (G n) σ : ℝ) ≤ _ by exact_mod_cast hb).trans
      (Nat.floor_le (by positivity))

/-! ### 2. Monotonicity Transfer from `G^+` and `G^-` to `G_{τ_2}` (Corollary 3.2) -/

/-- **Corollary 3.2 (monotone decreasing case)**:
If `𝒬` is a monotone decreasing graph property (`Antitone`) and `G_{p^+_n} ∈ 𝒬` whp where
`p^+_n ≥ min(2 log n / n, 1)` (in particular `G^+ = G_{2 log n / n}`), then `G_{τ_2} ∈ 𝒬` whp. -/
theorem cor_monotonicity_antitone (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε)
    (Q : ∀ n, SimpleGraph (V n) → Prop) (hQ : ∀ n, Antitone (Q n))
    (pPlus : ℕ → unitInterval)
    (hpPlus : ∀ᶠ n : ℕ in atTop, min (2 * Real.log (n : ℝ) / (n : ℝ)) 1 ≤ (pPlus n : ℝ))
    (hGp : Whp (fun n ↦ subgraphBinomial (G n) (pPlus n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H})) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | Q n (processGraph (G n) σ (tauTwo (G n) σ))}) := by
  let mPlusIn : ℕ → ℕ := fun n ↦
    Nat.floor ((2 * Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  have hG_pos := eventually_edgeCount_pos G A B hε hbal hdirac
  have hmPlus_le : ∀ᶠ n : ℕ in atTop, mPlusIn n ≤ edgeCount (G n) := by
    simpa [mPlusIn] using eventually_floor_mul_log_div_le G hG_pos 2
  let pPlusIn : ℕ → unitInterval := fun n ↦
    ⟨min ((mPlusIn n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  have hp_eq : ∀ᶠ n : ℕ in atTop, (pPlusIn n : ℝ) = (mPlusIn n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmPlus_le] with n hpos hle
    exact min_eq_left ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hle))
  have hpIn_whp : Whp (fun n ↦ subgraphBinomial (G n) (pPlusIn n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H}) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGp tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ by
        have : Countable (V n) := inferInstance
        have _ := isProbabilityMeasure_subgraphBinomial (G n) (pPlusIn n)
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
    filter_upwards [hG_pos, hp_eq, hpPlus, eventually_ge_atTop 2] with n hpos hpeq hp_min hn2
    have hec_pos : (0 : ℝ) < (edgeCount (G n) : ℝ) := by exact_mod_cast hpos
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hpIn_le : (pPlusIn n : ℝ) ≤ (pPlus n : ℝ) := by
      have h1 : (pPlusIn n : ℝ) ≤ 2 * Real.log (n : ℝ) / (n : ℝ) := by
        rw [hpeq, div_le_iff₀ hec_pos]
        exact Nat.floor_le (by positivity)
      exact (le_min h1 (pPlusIn n).2.2).trans hp_min
    exact subgraphBinomial_anti_of_antitone (G n) hpIn_le (hQ n)
  have htau_le : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ mPlusIn n}) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hitting_time_window_inward G A B hε hbal hdirac) tendsto_const_nhds
      (Eventually.of_forall fun n ↦ by
        have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
        exact measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _))
      (Eventually.of_forall fun n ↦ by
        have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  exact whp_processGraph_tauTwo_of_antitone G pPlusIn mPlusIn Q hQ hG_pos hmPlus_le hp_eq
    htau_le hpIn_whp

/-- **Corollary 3.2 (monotone increasing case)**:
If `𝒬` is a monotone increasing graph property (`Monotone`) and `G_{p^-_n} ∈ 𝒬` whp where
`p^-_n ≤ log n / n` (in particular `G^- = G_{log n / n}`), then `G_{τ_2} ∈ 𝒬` whp. -/
theorem cor_monotonicity_monotone (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε)
    (Q : ∀ n, SimpleGraph (V n) → Prop) (hQ : ∀ n, Monotone (Q n))
    (pMinus : ℕ → unitInterval)
    (hpMinus : ∀ᶠ n : ℕ in atTop, (pMinus n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ))
    (hGm : Whp (fun n ↦ subgraphBinomial (G n) (pMinus n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H})) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | Q n (processGraph (G n) σ (tauTwo (G n) σ))}) := by
  let mMinusIn : ℕ → ℕ := fun n ↦
    Nat.ceil ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  have hG_pos := eventually_edgeCount_pos G A B hε hbal hdirac
  have hmMinus_le : ∀ᶠ n : ℕ in atTop, mMinusIn n ≤ edgeCount (G n) := by
    simpa [mMinusIn] using eventually_ceil_mul_log_div_le G hG_pos 1
  let pMinusIn : ℕ → unitInterval := fun n ↦
    ⟨min ((mMinusIn n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  have hp_eq : ∀ᶠ n : ℕ in atTop, (pMinusIn n : ℝ) = (mMinusIn n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmMinus_le] with n hpos hle
    exact min_eq_left ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hle))
  have hpIn_whp : Whp (fun n ↦ subgraphBinomial (G n) (pMinusIn n))
      (fun n ↦ {H : SimpleGraph (V n) | Q n H}) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGm tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ by
        have : Countable (V n) := inferInstance
        have _ := isProbabilityMeasure_subgraphBinomial (G n) (pMinusIn n)
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
    filter_upwards [hG_pos, hp_eq, hpMinus] with n hpos hpeq hp_max
    have hec_pos : (0 : ℝ) < (edgeCount (G n) : ℝ) := by exact_mod_cast hpos
    have hp_le_In : (pMinus n : ℝ) ≤ (pMinusIn n : ℝ) := by
      have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ (pMinusIn n : ℝ) := by
        rw [hpeq, le_div_iff₀ hec_pos]
        exact Nat.le_ceil _
      exact hp_max.trans h1
    exact subgraphBinomial_mono_of_monotone (G n) hp_le_In (hQ n)
  have htau_ge : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | mMinusIn n ≤ tauTwo (G n) σ}) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hitting_time_window_inward G A B hε hbal hdirac) tendsto_const_nhds
      (Eventually.of_forall fun n ↦ by
        have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
        exact measureReal_mono (fun _ h ↦ h.1) (measure_ne_top _ _))
      (Eventually.of_forall fun n ↦ by
        have _ := isProbabilityMeasure_edgeOrderMeasure (G n)
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  exact whp_processGraph_tauTwo_of_monotone G pMinusIn mMinusIn Q hQ hG_pos hmMinus_le hp_eq
    htau_ge hpIn_whp

/-- **Corollary 3.2**: Combined monotone-decreasing (`G^+`) and
monotone-increasing (`G^-`) transfer to `G_{τ_2}`. -/
theorem cor_monotonicity (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    (∀ (Q : ∀ n, SimpleGraph (V n) → Prop), (∀ n, Antitone (Q n)) →
      Whp (fun n ↦ subgraphBinomial (G n)
        ⟨min (2 * Real.log (n : ℝ) / (n : ℝ)) 1,
          Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩)
        (fun n ↦ {H : SimpleGraph (V n) | Q n H}) →
      Whp (fun n ↦ edgeOrderMeasure (G n))
        (fun n ↦ {σ | Q n (processGraph (G n) σ (tauTwo (G n) σ))})) ∧
    (∀ (Q : ∀ n, SimpleGraph (V n) → Prop), (∀ n, Monotone (Q n)) →
      Whp (fun n ↦ subgraphBinomial (G n)
        ⟨min (Real.log (n : ℝ) / (n : ℝ)) 1,
          Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩)
        (fun n ↦ {H : SimpleGraph (V n) | Q n H}) →
      Whp (fun n ↦ edgeOrderMeasure (G n))
        (fun n ↦ {σ | Q n (processGraph (G n) σ (tauTwo (G n) σ))})) :=
  ⟨fun Q hQ hGp ↦ cor_monotonicity_antitone G A B hε hbal hdirac Q hQ _
      (Eventually.of_forall fun _ ↦ le_rfl) hGp,
   fun Q hQ hGm ↦ cor_monotonicity_monotone G A B hε hbal hdirac Q hQ _
      (Eventually.of_forall fun _ ↦ min_le_left _ _) hGm⟩

end HittingTimeWindowSection

end Papers.arxiv_2606_11992
