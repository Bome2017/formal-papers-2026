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

public import Papers.arxiv_2606_11992.Counterexample
public import Papers.arxiv_2606_11992.Defs
public import Papers.arxiv_2606_11992.RandomModels

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.UniformOn
import Papers.arxiv_2606_11992.HittingTimeWindow
import Papers.arxiv_2606_11992.Inequalities
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Uniform Positive-Probability Lower Bound and Concluding Open Problems

This module extends `Papers.«arxiv-2606.11992».Counterexample` with:

1. A uniform positive-probability lower bound `c ≤ ℙ(τ_2(G) < τ_ℋ(G))` across all `m ≥ 3` for
   `G = moonMoserCounterexampleGraph m`, proving that `τ_2(G) = τ_ℋ(G)` fails to hold with high
   probability at the Moon–Moser threshold `δ(G) = (n + 1) / 2`.
2. Concluding open problems on regular balanced bipartite graphs (`RegularSublinearMarginProblem`
   and `RegularMoonMoserProblem`) and the implication between them.

## Main declarations

* `Papers.«arxiv-2606.11992».exists_pos_prob_tauTwo_lt_tauHam_moonMoser`,
  `Papers.«arxiv-2606.11992».not_whp_tauTwo_eq_tauHam_moonMoser`: uniform positive probability
  lower bound for `τ_2(G) < τ_ℋ(G)` and failure of `Whp` coincidence at `δ(G) = (n + 1) / 2`.
* `Papers.«arxiv-2606.11992».RegularSublinearMarginProblem`,
  `Papers.«arxiv-2606.11992».RegularMoonMoserProblem`,
  `Papers.«arxiv-2606.11992».regularSublinearMarginProblem_of_regularMoonMoserProblem`: open
  problems on hitting times in regular balanced bipartite graphs.

## Source correspondence

* `arxiv__1_.tex` (Section 4, Proposition 4.1 and Problems
  4.2–4.3, lines 824–845).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 5. Uniform Positive-Probability Lower Bound and Failure of `τ_2 = τ_ℋ` whp -/

section UniformPositiveProbability

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinUniform {V : Type*} [Fintype V]
    (G : SimpleGraph V) : MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

private noncomputable def counterexampleTargetSet (m : ℕ) :
    Set (SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1))) := by
  classical
  exact {H | H ≤ moonMoserCounterexampleGraph m ∧ 2 ≤ minDeg H ∧
    edgeCount H < edgeCount (moonMoserCounterexampleGraph m) ∧
    3 ≤ #((counterexampleB₀ m).filter fun b ↦
      #((counterexampleA₀ m).filter fun a ↦ H.Adj a b) ≤ 1)}

private lemma mem_counterexampleTargetSet_iff {m : ℕ}
    {H : SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1))} [DecidableRel H.Adj] :
    H ∈ counterexampleTargetSet m ↔
      H ≤ moonMoserCounterexampleGraph m ∧ 2 ≤ minDeg H ∧
        edgeCount H < edgeCount (moonMoserCounterexampleGraph m) ∧
        3 ≤ #((counterexampleB₀ m).filter fun b ↦
          #((counterexampleA₀ m).filter fun a ↦ H.Adj a b) ≤ 1) := by
  classical
  simp only [counterexampleTargetSet, Set.mem_ofPred_eq]
  congr!

private lemma subgraphBinomial_le_edgeOrderMeasure_tauTwo_lt_tauHam {m : ℕ} (p : unitInterval) :
    (subgraphBinomial (moonMoserCounterexampleGraph m) p).real (counterexampleTargetSet m) ≤
      (edgeOrderMeasure (moonMoserCounterexampleGraph m)).real
        {σ | tauTwo (moonMoserCounterexampleGraph m) σ <
          tauHam (moonMoserCounterexampleGraph m) σ} := by
  classical
  let G := moonMoserCounterexampleGraph m
  let F : Finset (SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1))) :=
    (Set.toFinite (counterexampleTargetSet m)).toFinset
  have hF_coe : (F : Set (SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)))) =
      counterexampleTargetSet m := (Set.toFinite _).coe_toFinset
  have hFG : ∀ H ∈ F, H ≤ G := fun H hH ↦
    (mem_counterexampleTargetSet_iff.mp ((Set.toFinite _).mem_toFinset.mp hH)).1
  have _ := isProbabilityMeasure_edgeOrderMeasure G
  rw [← hF_coe, subgraphBinomial_real_eq_sum G p F hFG]
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.Iic (edgeCount G)) (g := edgeCount)
    (fun H hH ↦ Finset.mem_Iic.mpr (edgeCount_mono (hFG H hH)))
    (fun H ↦ (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H))]
  obtain ⟨Q, hQ⟩ : ∃ Q : SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) → Prop,
      Q = fun H ↦ H ∈ F := ⟨_, rfl⟩
  have hF_eq_Q : (F : Set (SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)))) = {H | Q H} := by
    ext H; simp [hQ]
  have hunif_le : ∀ k ∈ Finset.Iic (edgeCount G),
      (subgraphUniform G k).real (F : Set _) ≤
        (edgeOrderMeasure G).real {σ | tauTwo G σ < tauHam G σ} := by
    intro k hk_mem
    have hk : k ≤ edgeCount G := Finset.mem_Iic.mp hk_mem
    by_cases hk_lt : k < edgeCount G
    · rw [← map_edgeOrderMeasure_processGraph G hk, measureReal_def,
        Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
        ← measureReal_def]
      refine measureReal_mono (fun σ hσ ↦ ?_) (measure_ne_top _ _)
      have hmem : processGraph G σ k ∈ counterexampleTargetSet m := by rwa [← hF_coe]
      obtain ⟨hHG, hmin, _, h3⟩ := mem_counterexampleTargetSet_iff.mp hmem
      have htau2 : tauTwo G σ ≤ k := by rw [tauTwo_def]; exact hittingTime_le_of_exists hk hmin
      have hnotHam : ¬ (processGraph G σ k).IsHamiltonian :=
        not_isHamiltonian_of_three_low_deg_B₀ hHG (Finset.filter_subset _ _) h3
          (fun b hb ↦ (Finset.mem_filter.mp hb).2)
      have htauHam : k < tauHam G σ := by
        rw [tauHam_def]
        exact lt_hittingTime_of_antitone_not (fun hle hH ↦ hH.mono hle) hk_lt hnotHam
      exact lt_of_le_of_lt htau2 htauHam
    · have hk_eq : k = edgeCount G := by omega
      have hzero : (subgraphUniform G k).real (F : Set _) = 0 := by
        rw [hF_eq_Q, subgraphUniform_real_eq_card_div G Q, div_eq_zero_iff]
        left; norm_cast
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro H hH
        obtain ⟨_, _, hHk, hQH⟩ := Finset.mem_filter.mp hH
        rw [hQ] at hQH
        have hlt :=
          (mem_counterexampleTargetSet_iff.mp ((Set.toFinite _).mem_toFinset.mp hQH)).2.2.1
        change edgeCount H < edgeCount G at hlt
        omega
      rw [hzero]
      exact measureReal_nonneg
  have hcard_k : ∀ k ∈ Finset.Iic (edgeCount G),
      (#(F.filter fun H ↦ edgeCount H = k) : ℝ) ≤
        (subgraphUniform G k).real (F : Set _) * ((edgeCount G).choose k : ℝ) := by
    intro k hk_mem
    have hk : k ≤ edgeCount G := Finset.mem_Iic.mp hk_mem
    have hchoose_pos : (0 : ℝ) < ((edgeCount G).choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hk)
    have _ := isProbabilityMeasure_subgraphUniform hk
    let S_k : Finset (SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1))) :=
      F.filter fun H ↦ edgeCount H = k
    have hsub_F : (S_k : Set (SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)))) ⊆ (F : Set _) :=
      Finset.coe_subset.mpr (Finset.filter_subset _ _)
    have hS_meas : (subgraphUniform G k).real (S_k : Set _) ≤
        (subgraphUniform G k).real (F : Set _) :=
      measureReal_mono hsub_F (measure_ne_top _ _)
    have hU_fin : {H : SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) |
        H ≤ G ∧ edgeCount H = k}.Finite := Set.toFinite _
    have hU_card : #hU_fin.toFinset = (edgeCount G).choose k := by
      have himg : hU_fin.toFinset.image edgeFin = (edgeFin G).powersetCard k := by
        ext E
        simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          Finset.mem_powersetCard]
        refine ⟨fun ⟨H, ⟨hHG, hHk⟩, hHE⟩ ↦ ⟨hHE ▸ edgeFin_mono hHG, hHE ▸ hHk⟩,
          fun ⟨hEG, hEk⟩ ↦ ?_⟩
        refine ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 _)), ⟨?_, ?_⟩, ?_⟩
        · intro u v hadj; rw [SimpleGraph.fromEdgeSet_adj] at hadj
          exact mem_edgeFin_iff.mp (hEG hadj.1)
        · rw [edgeCount_def]
          have hfin : edgeFin (SimpleGraph.fromEdgeSet (E : Set (Sym2 _))) = E := by
            ext e
            simp only [mem_edgeFin_iff, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
              Finset.mem_coe]
            exact ⟨fun h ↦ h.1, fun he ↦
              ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))⟩⟩
          rwa [hfin]
        · ext e
          simp only [mem_edgeFin_iff, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
            Finset.mem_coe]
          exact ⟨fun h ↦ h.1, fun he ↦
            ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin_iff.mp (hEG he))⟩⟩
      have hinj : Set.InjOn edgeFin
          (hU_fin.toFinset : Set (SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)))) := by
        intro H₁ _ H₂ _ h; ext u v
        have h1 : s(u, v) ∈ edgeFin H₁ ↔ s(u, v) ∈ edgeFin H₂ := by
          rw [show edgeFin H₁ = edgeFin H₂ from h]
        simpa [mem_edgeFin_iff, SimpleGraph.mem_edgeSet] using h1
      rw [← Finset.card_image_of_injOn (s := hU_fin.toFinset)
          (f := edgeFin) hinj, himg, Finset.card_powersetCard, ← edgeCount_def]
    have hU_meas : MeasurableSet {H : SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) |
        H ≤ G ∧ edgeCount H = k} := hU_fin.measurableSet
    have h_inter : {H : SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) |
        H ≤ G ∧ edgeCount H = k} ∩ (S_k : Set _) = (S_k : Set _) := by
      ext H
      refine ⟨fun h ↦ h.2, fun hH ↦ ?_⟩
      have hH' := Finset.mem_filter.mp (Finset.mem_coe.mp hH)
      exact ⟨⟨hFG H hH'.1, hH'.2⟩, hH⟩
    have hSk_fin : ({H : SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) |
        H ≤ G ∧ edgeCount H = k} ∩ (S_k : Set _)).Finite := Set.toFinite _
    have hSk_card : #hSk_fin.toFinset = #S_k := by
      congr 1; ext H; simp [h_inter]
    have hS_eq : (subgraphUniform G k).real (S_k : Set _) =
        (#S_k : ℝ) / ((edgeCount G).choose k : ℝ) := by
      rw [subgraphUniform_def, measureReal_def, ProbabilityTheory.uniformOn,
        ProbabilityTheory.cond_apply hU_meas,
        Measure.count_apply_finite _ hU_fin, Measure.count_apply_finite _ hSk_fin,
        hU_card, hSk_card, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, mul_comm, ← div_eq_mul_inv]
    rw [hS_eq] at hS_meas
    exact (div_le_iff₀ hchoose_pos).mp hS_meas
  calc
    ∑ k ∈ Finset.Iic (edgeCount G),
        ∑ H ∈ F.filter (fun H ↦ edgeCount H = k),
          (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H)
        ≤ ∑ k ∈ Finset.Iic (edgeCount G),
            (subgraphUniform G k).real (F : Set _) *
              (((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k *
                (1 - (p : ℝ)) ^ (edgeCount G - k)) := by
          refine Finset.sum_le_sum fun k hk_mem ↦ ?_
          have hconst : ∀ H ∈ F.filter (fun H ↦ edgeCount H = k),
              (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) =
                (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k) := fun H hH ↦ by
            rw [(Finset.mem_filter.mp hH).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          have hp0 : 0 ≤ (p : ℝ) := p.2.1
          have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
          calc
            (#(F.filter fun H ↦ edgeCount H = k) : ℝ) *
                ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k))
                ≤ ((subgraphUniform G k).real (F : Set _) * ((edgeCount G).choose k : ℝ)) *
                    ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (edgeCount G - k)) :=
                  mul_le_mul_of_nonneg_right (hcard_k k hk_mem) (by positivity)
            _ = (subgraphUniform G k).real (F : Set _) *
                  (((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k *
                    (1 - (p : ℝ)) ^ (edgeCount G - k)) := by ring
    _ ≤ ∑ k ∈ Finset.Iic (edgeCount G),
          (edgeOrderMeasure G).real {σ | tauTwo G σ < tauHam G σ} *
            (((edgeCount G).choose k : ℝ) * (p : ℝ) ^ k *
              (1 - (p : ℝ)) ^ (edgeCount G - k)) := by
          refine Finset.sum_le_sum fun k hk_mem ↦ ?_
          have hp0 : 0 ≤ (p : ℝ) := p.2.1
          have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
          exact mul_le_mul_of_nonneg_right (hunif_le k hk_mem) (by positivity)
    _ = (edgeOrderMeasure G).real {σ | tauTwo G σ < tauHam G σ} := by
          rw [← Finset.mul_sum, binomial_pmf_sum_one (edgeCount G) p, mul_one]

private lemma subgraphBinomial_disjoint_sup_le {V : Type*} [Finite V]
    {G G₁ G₂ : SimpleGraph V} (hsup : G₁ ⊔ G₂ = G)
    (hdisj : ∀ u v : V, ¬ (G₁.Adj u v ∧ G₂.Adj u v))
    (p : unitInterval) {S₁ S₂ S : Set (SimpleGraph V)}
    (hS₁ : ∀ H₁ ∈ S₁, H₁ ≤ G₁) (hS₂ : ∀ H₂ ∈ S₂, H₂ ≤ G₂) (hSG : ∀ H ∈ S, H ≤ G)
    (hmem : ∀ H₁ ∈ S₁, ∀ H₂ ∈ S₂, H₁ ⊔ H₂ ∈ S) :
    (subgraphBinomial G₁ p).real S₁ * (subgraphBinomial G₂ p).real S₂ ≤
      (subgraphBinomial G p).real S := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let F₁ := (Set.toFinite S₁).toFinset
  let F₂ := (Set.toFinite S₂).toFinset
  let F := (Set.toFinite S).toFinset
  have hF₁ : ∀ H₁ ∈ F₁, H₁ ≤ G₁ := fun H₁ h ↦ hS₁ H₁ ((Set.toFinite S₁).mem_toFinset.mp h)
  have hF₂ : ∀ H₂ ∈ F₂, H₂ ≤ G₂ := fun H₂ h ↦ hS₂ H₂ ((Set.toFinite S₂).mem_toFinset.mp h)
  have hFG : ∀ H ∈ F, H ≤ G := fun H h ↦ hSG H ((Set.toFinite S).mem_toFinset.mp h)
  have hedge_add : ∀ {H₁ H₂ : SimpleGraph V}, H₁ ≤ G₁ → H₂ ≤ G₂ →
      edgeCount (H₁ ⊔ H₂) = edgeCount H₁ + edgeCount H₂ := by
    intro H₁ H₂ h1 h2
    have hfin_eq : edgeFin (H₁ ⊔ H₂) = edgeFin H₁ ∪ edgeFin H₂ := by
      ext ⟨u, v⟩; simp [mem_edgeFin_iff, mem_edgeSet]
    have hfin_disj : Disjoint (edgeFin H₁) (edgeFin H₂) := by
      rw [Finset.disjoint_left]; rintro ⟨u, v⟩ he1 he2
      rw [mem_edgeFin_iff, mem_edgeSet] at he1 he2
      exact hdisj u v ⟨h1 he1, h2 he2⟩
    rw [edgeCount_def, edgeCount_def, edgeCount_def, hfin_eq,
      Finset.card_union_of_disjoint hfin_disj]
  have hG_cnt : edgeCount G = edgeCount G₁ + edgeCount G₂ := hsup ▸ hedge_add le_rfl le_rfl
  have hinj : ∀ x ∈ F₁ ×ˢ F₂, ∀ y ∈ F₁ ×ˢ F₂, x.1 ⊔ x.2 = y.1 ⊔ y.2 → x = y := by
    rintro ⟨H₁, H₂⟩ hx ⟨H₁', H₂'⟩ hy heq
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩
    dsimp only at heq
    refine Prod.ext (SimpleGraph.ext ?_) (SimpleGraph.ext ?_)
    · ext u v
      have h1 : H₁.Adj u v ↔ (H₁ ⊔ H₂).Adj u v ∧ G₁.Adj u v :=
        ⟨fun h ↦ ⟨Or.inl h, hF₁ H₁ hx1 h⟩,
          fun ⟨h, hG1⟩ ↦ h.resolve_right fun h2 ↦ hdisj u v ⟨hG1, hF₂ H₂ hx2 h2⟩⟩
      have h2 : H₁'.Adj u v ↔ (H₁' ⊔ H₂').Adj u v ∧ G₁.Adj u v :=
        ⟨fun h ↦ ⟨Or.inl h, hF₁ H₁' hy1 h⟩,
          fun ⟨h, hG1⟩ ↦ h.resolve_right fun h2 ↦ hdisj u v ⟨hG1, hF₂ H₂' hy2 h2⟩⟩
      rw [h1, h2, heq]
    · ext u v
      have h1 : H₂.Adj u v ↔ (H₁ ⊔ H₂).Adj u v ∧ G₂.Adj u v :=
        ⟨fun h ↦ ⟨Or.inr h, hF₂ H₂ hx2 h⟩,
          fun ⟨h, hG2⟩ ↦ h.resolve_left fun h1 ↦ hdisj u v ⟨hF₁ H₁ hx1 h1, hG2⟩⟩
      have h2 : H₂'.Adj u v ↔ (H₁' ⊔ H₂').Adj u v ∧ G₂.Adj u v :=
        ⟨fun h ↦ ⟨Or.inr h, hF₂ H₂' hy2 h⟩,
          fun ⟨h, hG2⟩ ↦ h.resolve_left fun h1 ↦ hdisj u v ⟨hF₁ H₁' hy1 h1, hG2⟩⟩
      rw [h1, h2, heq]
  rw [← (Set.toFinite S₁).coe_toFinset, ← (Set.toFinite S₂).coe_toFinset,
    ← (Set.toFinite S).coe_toFinset,
    subgraphBinomial_real_eq_sum G₁ p F₁ hF₁,
    subgraphBinomial_real_eq_sum G₂ p F₂ hF₂,
    subgraphBinomial_real_eq_sum G p F hFG, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let fsup : SimpleGraph V × SimpleGraph V → SimpleGraph V := fun x ↦ x.1 ⊔ x.2
  have himg_sub : (F₁ ×ˢ F₂).image fsup ⊆ F := by
    intro H hH
    rcases Finset.mem_image.mp hH with ⟨⟨H₁, H₂⟩, hx, rfl⟩
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    exact (Set.toFinite S).mem_toFinset.mpr
      (hmem H₁ ((Set.toFinite S₁).mem_toFinset.mp hx1) H₂ ((Set.toFinite S₂).mem_toFinset.mp hx2))
  calc
    ∑ x ∈ F₁ ×ˢ F₂,
        ((p : ℝ) ^ edgeCount x.1 * (1 - (p : ℝ)) ^ (edgeCount G₁ - edgeCount x.1)) *
          ((p : ℝ) ^ edgeCount x.2 * (1 - (p : ℝ)) ^ (edgeCount G₂ - edgeCount x.2))
        = ∑ x ∈ F₁ ×ˢ F₂,
            (p : ℝ) ^ edgeCount (fsup x) *
              (1 - (p : ℝ)) ^ (edgeCount G - edgeCount (fsup x)) := by
          refine Finset.sum_congr rfl fun ⟨H₁, H₂⟩ hx ↦ ?_
          dsimp only [fsup]
          rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
          have hc1 := edgeCount_mono (hF₁ H₁ hx1)
          have hc2 := edgeCount_mono (hF₂ H₂ hx2)
          have hadd := hedge_add (hF₁ H₁ hx1) (hF₂ H₂ hx2)
          have hsub : edgeCount G - (edgeCount H₁ + edgeCount H₂) =
              (edgeCount G₁ - edgeCount H₁) + (edgeCount G₂ - edgeCount H₂) := by omega
          rw [hadd, hsub, pow_add, pow_add]
          ring
    _ = ∑ H ∈ (F₁ ×ˢ F₂).image fsup,
          (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) :=
          (Finset.sum_image (f := fun H ↦ (p : ℝ) ^ edgeCount H *
            (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H)) hinj).symm
    _ ≤ ∑ H ∈ F, (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G - edgeCount H) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun H _ _ ↦ ?_
          have hp0 : 0 ≤ (p : ℝ) := p.2.1
          have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
          positivity

private lemma subgraphBinomial_all_deg_ge_two_ge {V : Type*} [Fintype V]
    (G' : SimpleGraph V) (p : unitInterval) (W : Finset V) (d₀ : ℕ)
    (hd₀ : ∀ v ∈ W, d₀ ≤ deg G' v) :
    1 - (#W : ℝ) * (Bin(d₀, p)).real (Set.Iic 1) ≤
      (subgraphBinomial G' p).real {H : SimpleGraph V | H ≤ G' ∧ ∀ v ∈ W, 2 ≤ deg H v} := by
  classical
  have : Countable V := inferInstance
  have _ := isProbabilityMeasure_subgraphBinomial G' p
  let allSub : Set (SimpleGraph V) := {H | H ≤ G'}
  let good : Set (SimpleGraph V) := {H | H ≤ G' ∧ ∀ v ∈ W, 2 ≤ deg H v}
  have hall_one : (subgraphBinomial G' p).real allSub = 1 := by
    let C : Finset (Sym2 V) := Finset.univ \ edgeFin G'
    have hC_prob : setBer(G'.edgeSet, p)
        {E : Set (Sym2 V) | Disjoint (C : Set (Sym2 V)) E} = 1 := by
      rw [setBernoulli_disjoint_finset_eq_pow_filter]
      convert pow_zero _
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun e heC heG' ↦ (Finset.mem_sdiff.mp heC).2 (mem_edgeFin_iff.mpr heG')
    have hsub_pre : {E : Set (Sym2 V) | Disjoint (C : Set (Sym2 V)) E} ⊆
        SimpleGraph.fromEdgeSet ⁻¹' allSub := by
      intro E hE u v hadj
      rw [fromEdgeSet_adj] at hadj
      by_contra hnotG'
      exact Set.disjoint_left.mp hE (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hfin ↦ hnotG' (mem_edgeFin_iff.mp hfin)⟩) hadj.1
    have h1 : (1 : ℝ≥0∞) ≤ (subgraphBinomial G' p) allSub := by
      rw [subgraphBinomial_def, Measure.map_apply measurable_fromEdgeSet
        (Set.toFinite _).measurableSet, ← hC_prob]
      exact measure_mono hsub_pre
    simp [measureReal_def, le_antisymm prob_le_one h1]
  have hsplit : (subgraphBinomial G' p).real good +
      (subgraphBinomial G' p).real (allSub \ good) = 1 := by
    rw [← measureReal_union disjoint_sdiff_self_right (Set.toFinite _).measurableSet,
      Set.union_sdiff_cancel (fun _ (h : _ ∈ good) ↦ h.1), hall_one]
  have hbad_sub : allSub \ good ⊆ ⋃ v ∈ W, {H : SimpleGraph V | deg H v ≤ 1} := by
    intro H ⟨hHG', hHnot⟩
    have hnot_all : ¬ ∀ v ∈ W, 2 ≤ deg H v := fun hall ↦ hHnot ⟨hHG', hall⟩
    push Not at hnot_all
    obtain ⟨v, hvW, hlt⟩ := hnot_all
    exact Set.mem_biUnion hvW (by simp only [Set.mem_ofPred_eq]; omega)
  have hbad_le : (subgraphBinomial G' p).real (allSub \ good) ≤
      (#W : ℝ) * (Bin(d₀, p)).real (Set.Iic 1) := by
    calc
      (subgraphBinomial G' p).real (allSub \ good)
          ≤ ∑ v ∈ W, (subgraphBinomial G' p).real {H : SimpleGraph V | deg H v ≤ 1} :=
            (measureReal_mono hbad_sub (measure_ne_top _ _)).trans
              (measureReal_biUnion_finset_le W _)
      _ = ∑ v ∈ W, (Bin(deg G' v, p)).real (Set.Iic 1) :=
            Finset.sum_congr rfl fun v _ ↦ subgraphBinomial_deg_le_real_eq G' p v 1
      _ ≤ ∑ _v ∈ W, (Bin(d₀, p)).real (Set.Iic 1) :=
            Finset.sum_le_sum fun v hv ↦ binomial_real_Iic_one_anti p (hd₀ v hv)
      _ = (#W : ℝ) * (Bin(d₀, p)).real (Set.Iic 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith only [hsplit, hbad_le]

private def counterexampleG₁ (m : ℕ) :
    SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => i.val < m ∧ j.val < m + 1
    | Sum.inr j, Sum.inl i => i.val < m ∧ j.val < m + 1
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | j <;> rcases y with i' | j' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | j <;> exact h⟩

private def counterexampleG₂₃ (m : ℕ) :
    SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr _ => m ≤ i.val
    | Sum.inr _, Sum.inl i => m ≤ i.val
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | j <;> rcases y with i' | j' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | j <;> exact h⟩

private def counterexampleG₁Star (m : ℕ)
    (S : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1))) :
    SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => i.val < m ∧ j.val < m + 1 ∧ Sum.inr j ∈ S
    | Sum.inr j, Sum.inl i => i.val < m ∧ j.val < m + 1 ∧ Sum.inr j ∈ S
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | j <;> rcases y with i' | j' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | j <;> exact h⟩

private def counterexampleG₁Rest (m : ℕ)
    (S : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1))) :
    SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => i.val < m ∧ j.val < m + 1 ∧ Sum.inr j ∉ S
    | Sum.inr j, Sum.inl i => i.val < m ∧ j.val < m + 1 ∧ Sum.inr j ∉ S
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | j <;> rcases y with i' | j' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | j <;> exact h⟩

private def starChoiceGraph (m : ℕ)
    (S : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)))
    (f : ↥S → ↥(counterexampleA₀ m)) :
    SimpleGraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inr j => ∃ b : ↥S, b.1 = Sum.inr j ∧ (f b).1 = Sum.inl i
    | Sum.inr j, Sum.inl i => ∃ b : ↥S, b.1 = Sum.inr j ∧ (f b).1 = Sum.inl i
    | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | j <;> rcases y with i' | j' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | j <;> exact h⟩

private lemma subgraphBinomial_star_ge {m : ℕ} (_hm : 1 ≤ m)
    {S : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1))}
    (hSB₀ : S ⊆ counterexampleB₀ m) (hScard : #S = 3) (p : unitInterval) :
    ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (m - 1)) ^ 3 ≤
      (subgraphBinomial (counterexampleG₁Star m S) p).real
        {H | H ≤ counterexampleG₁Star m S ∧
          ∀ b ∈ S, (by classical exact #((counterexampleA₀ m).filter fun a ↦ H.Adj a b)) = 1} := by
  classical
  have _ := isProbabilityMeasure_subgraphBinomial (counterexampleG₁Star m S) p
  let G_S := counterexampleG₁Star m S
  let A₀ := counterexampleA₀ m
  have hG_S_cnt : edgeCount G_S = 3 * m := by
    rw [edgeCount_def]
    have hbij : #(edgeFin G_S) = #(A₀ ×ˢ S) := by
      symm
      refine Finset.card_bij (fun x _ ↦ s(x.1, x.2)) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hx
        rcases Finset.mem_product.mp hx with ⟨ha, hb⟩
        have hbB₀ := hSB₀ hb
        rcases a with i | j
        · rcases b with i' | j'
          · exact (not_mem_counterexampleB₀_inl m i' hbB₀).elim
          · rw [mem_edgeFin_iff, mem_edgeSet]
            exact ⟨(mem_counterexampleA₀_inl m i).mp ha,
              (mem_counterexampleB₀_inr m j').mp hbB₀, hb⟩
        · exact (not_mem_counterexampleA₀_inr m j ha).elim
      · rintro ⟨a₁, b₁⟩ hx₁ ⟨a₂, b₂⟩ hx₂ heq
        rcases Finset.mem_product.mp hx₁ with ⟨ha₁, hb₁⟩
        rcases Finset.mem_product.mp hx₂ with ⟨_, hb₂⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rcases a₁ with i | j
          · exact (not_mem_counterexampleB₀_inl m i (hSB₀ hb₂)).elim
          · exact (not_mem_counterexampleA₀_inr m j ha₁).elim
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFin_iff, mem_edgeSet] at he
          rcases x with i | j <;> rcases y with i' | j'
          · exact False.elim he
          · exact ⟨(Sum.inl i, Sum.inr j'), Finset.mem_product.mpr
              ⟨(mem_counterexampleA₀_inl m i).mpr he.1, he.2.2⟩, rfl⟩
          · exact ⟨(Sum.inl i', Sum.inr j), Finset.mem_product.mpr
              ⟨(mem_counterexampleA₀_inl m i').mpr he.1, he.2.2⟩, Sym2.eq_swap⟩
          · exact False.elim he
    rw [hbij, Finset.card_product, card_counterexampleA₀, hScard]; ring
  have hf_le : ∀ f : ↥S → ↥A₀, starChoiceGraph m S f ≤ G_S := by
    intro f x y hadj
    rcases x with i | j <;> rcases y with i' | j' <;>
      simp only [starChoiceGraph, G_S, counterexampleG₁Star] at hadj ⊢
    · obtain ⟨b, hb_eq, hf_eq⟩ := hadj
      exact ⟨(mem_counterexampleA₀_inl m i).mp (hf_eq ▸ (f b).2),
        (mem_counterexampleB₀_inr m j').mp (hb_eq ▸ hSB₀ b.2), hb_eq ▸ b.2⟩
    · obtain ⟨b, hb_eq, hf_eq⟩ := hadj
      exact ⟨(mem_counterexampleA₀_inl m i').mp (hf_eq ▸ (f b).2),
        (mem_counterexampleB₀_inr m j).mp (hb_eq ▸ hSB₀ b.2), hb_eq ▸ b.2⟩
  have hf_cnt : ∀ f : ↥S → ↥A₀, edgeCount (starChoiceGraph m S f) = 3 := by
    intro f
    rw [edgeCount_def, ← hScard]
    symm
    refine Finset.card_bij (fun (b : Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) (hb : b ∈ S) ↦
        s((f ⟨b, hb⟩).1, b)) ?_ ?_ ?_
    · intro b hb
      rcases hfb : (f ⟨b, hb⟩).1 with i | j
      · rcases hb_eq : b with i' | j'
        · exact (not_mem_counterexampleB₀_inl m i' (hb_eq ▸ hSB₀ hb)).elim
        · rw [mem_edgeFin_iff, mem_edgeSet]; exact ⟨⟨b, hb⟩, hb_eq, hfb⟩
      · exact (not_mem_counterexampleA₀_inr m j (hfb ▸ (f ⟨b, hb⟩).2)).elim
    · intro b₁ hb₁ b₂ hb₂ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, hb_eq⟩ | ⟨hab, _⟩
      · exact hb_eq
      · rcases hfb : (f ⟨b₁, hb₁⟩).1 with i | j
        · exact (not_mem_counterexampleB₀_inl m i ((hfb.symm.trans hab) ▸ hSB₀ hb₂)).elim
        · exact (not_mem_counterexampleA₀_inr m j (hfb ▸ (f ⟨b₁, hb₁⟩).2)).elim
    · intro e he
      obtain ⟨x, y⟩ := e
      rw [mem_edgeFin_iff, mem_edgeSet] at he
      rcases x with i | j <;> rcases y with i' | j'
      · exact False.elim he
      · obtain ⟨b, hb_eq, hf_eq⟩ := he
        exact ⟨b.1, b.2, by rw [hf_eq, hb_eq]⟩
      · obtain ⟨b, hb_eq, hf_eq⟩ := he
        exact ⟨b.1, b.2, by rw [hf_eq, hb_eq, Sym2.eq_swap]⟩
      · exact False.elim he
  have hf_deg1 : ∀ (f : ↥S → ↥A₀) (b : Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) (hb : b ∈ S),
      (by classical exact #(A₀.filter fun a ↦ (starChoiceGraph m S f).Adj a b)) = 1 := by
    intro f b hb
    suffices hfilt_eq : (A₀.filter fun a ↦ (starChoiceGraph m S f).Adj a b) = {(f ⟨b, hb⟩).1} by
      have hcard : #(A₀.filter fun a ↦ (starChoiceGraph m S f).Adj a b) = 1 := by
        rw [hfilt_eq, Finset.card_singleton]
      convert hcard
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨ha, hadj⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases a with i | j
      · rcases b with i' | j'
        · exact (not_mem_counterexampleB₀_inl m i' (hSB₀ hb)).elim
        · obtain ⟨b', hb'_eq, hf'_eq⟩ := hadj
          exact hf'_eq.symm.trans (congrArg (fun x : ↥S ↦ (f x).1) (Subtype.ext hb'_eq))
      · exact (not_mem_counterexampleA₀_inr m j ha).elim
    · subst h
      refine ⟨(f ⟨b, hb⟩).2, ?_⟩
      rcases hfb : (f ⟨b, hb⟩).1 with i | j
      · rcases b with i' | j'
        · exact (not_mem_counterexampleB₀_inl m i' (hSB₀ hb)).elim
        · exact ⟨⟨Sum.inr j', hb⟩, rfl, hfb⟩
      · exact (not_mem_counterexampleA₀_inr m j (hfb ▸ (f ⟨b, hb⟩).2)).elim
  have hf_inj : Function.Injective (starChoiceGraph m S) := by
    intro f₁ f₂ heq
    funext b; apply Subtype.ext
    rcases hfb : (f₁ b).1 with i | j
    · rcases hb : b.1 with i' | j'
      · exact (not_mem_counterexampleB₀_inl m i' (hb ▸ hSB₀ b.2)).elim
      · have hadj1 : (starChoiceGraph m S f₁).Adj (Sum.inl i) (Sum.inr j') := ⟨b, hb, hfb⟩
        rw [heq] at hadj1
        obtain ⟨b', hb'_eq, hf'_eq⟩ := hadj1
        have hbb' : b' = b := Subtype.ext (hb'_eq.trans hb.symm)
        subst hbb'
        exact hf'_eq.symm
    · exact (not_mem_counterexampleA₀_inr m j (hfb ▸ (f₁ b).2)).elim
  let img := (Finset.univ : Finset (↥S → ↥A₀)).image (starChoiceGraph m S)
  have himg_card : #img = m ^ 3 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, card_counterexampleA₀, hScard]
  have himg_le : ∀ H ∈ img, H ≤ G_S := fun H hH ↦ by
    rcases Finset.mem_image.mp hH with ⟨f, _, rfl⟩; exact hf_le f
  have himg_sub : (img : Set _) ⊆
      {H | H ≤ G_S ∧ ∀ b ∈ S, (by classical exact #(A₀.filter fun a ↦ H.Adj a b)) = 1} := by
    intro H hH
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH) with ⟨f, _, rfl⟩
    exact ⟨hf_le f, hf_deg1 f⟩
  calc
    ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (m - 1)) ^ 3
        = (#img : ℝ) * ((p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ (3 * m - 3)) := by
          rw [himg_card, Nat.cast_pow]
          have hexp : 3 * m - 3 = (m - 1) * 3 := by omega
          rw [hexp, pow_mul]; ring
    _ = ∑ H ∈ img,
          (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G_S - edgeCount H) := by
          have hconst : ∀ H ∈ img,
              (p : ℝ) ^ edgeCount H * (1 - (p : ℝ)) ^ (edgeCount G_S - edgeCount H) =
                (p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ (3 * m - 3) := fun H hH ↦ by
            rcases Finset.mem_image.mp hH with ⟨f, _, rfl⟩; rw [hf_cnt f, hG_S_cnt]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (subgraphBinomial G_S p).real (img : Set _) :=
          subgraphBinomial_real_subset_le G_S p img himg_le
    _ ≤ _ := measureReal_mono himg_sub (measure_ne_top _ _)

private lemma cube_div_twelve_le_choose_three {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ 3 / 12 ≤ ((m + 1).choose 3 : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 := Nat.choose_succ_right_eq (k + 3) 2
  have h2 := Nat.choose_succ_right_eq (k + 3) 1
  have hprod_nat : (k + 3).choose 3 * 6 = (k + 3) * (k + 2) * (k + 1) := by
    calc
      (k + 3).choose 3 * 6 = ((k + 3).choose 3 * 3) * 2 := by ring
      _ = ((k + 3).choose 2 * (k + 1)) * 2 := by rw [h1]; rfl
      _ = ((k + 3).choose 2 * 2) * (k + 1) := by ring
      _ = ((k + 3).choose 1 * (k + 2)) * (k + 1) := by rw [h2]; rfl
      _ = (k + 3) * (k + 2) * (k + 1) := by rw [Nat.choose_one_right]
  have hprod_real : (((k + 2 + 1).choose 3 : ℕ) : ℝ) * 12 =
      2 * ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
    have hcast : (((k + 3).choose 3 * 6 : ℕ) : ℝ) =
        (((k + 3) * (k + 2) * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    push_cast at hcast ⊢
    linarith only [hcast]
  have hdiff : 2 * ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) - ((k : ℝ) + 2) ^ 3 =
      ((k : ℝ) + 2) * ((k : ℝ) ^ 2 + 4 * (k : ℝ) + 2) := by ring
  have hpos : 0 ≤ ((k : ℝ) + 2) * ((k : ℝ) ^ 2 + 4 * (k : ℝ) + 2) := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]
  push_cast
  linarith only [hprod_real, hdiff, hpos]

private lemma eventually_counterexample_prob_bounds :
    ∀ᶠ m : ℕ in atTop, ∃ p : unitInterval,
      ((3 * m + 2 : ℕ) : ℝ) * (Bin(m - 2, p)).real (Set.Iic 1) ≤ 1 / 2 ∧
        Real.exp (-6) / (m : ℝ) ≤ (m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (m - 1) := by
  have hlog_ge : ∀ᶠ m : ℕ in atTop, 16 ≤ Real.log (m : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16
  have hdiv_small : ∀ᶠ m : ℕ in atTop, Real.log (m : ℝ) / (m : ℝ) ≤ 1 / 8 :=
    (tendsto_log_div_self_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono
      fun _ h ↦ h.le
  have hsq_small : ∀ᶠ m : ℕ in atTop,
      (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ (-1 : ℝ) ≤ 1 / 8 :=
    ((tendsto_log_pow_mul_rpow_neg_zero 2 zero_lt_one).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 4, hlog_ge, hdiv_small, hsq_small] with
    m hm4 hL16 hLm hL2m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set L := Real.log (m : ℝ)
  set LL := Real.log L
  have hL_pos : 0 < L := by linarith only [hL16]
  have hLL_nn : 0 ≤ LL := Real.log_nonneg (by linarith only [hL16])
  have hLL_le : LL ≤ L / 2 := by
    let s := Real.sqrt L
    have hs_sq : s ^ 2 = L := Real.sq_sqrt hL_pos.le
    have hLL_eq : LL = 2 * Real.log s := by
      dsimp only [LL]; rw [← hs_sq, Real.log_pow]; norm_num
    have hlogs : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
    have hquad : 0 ≤ (s - 2) ^ 2 := sq_nonneg (s - 2)
    have hexpand : (s - 2) ^ 2 = s ^ 2 - 4 * s + 4 := by ring
    linarith only [hs_sq, hLL_eq, hlogs, hquad, hexpand]
  have hnum_le : 1 + (L + LL + 5) ≤ 2 * L := by linarith only [hL16, hLL_le]
  set x := (L + LL + 5) / (m : ℝ)
  have hx_nn : 0 ≤ x := div_nonneg (by linarith only [hL16, hLL_nn]) hm_pos.le
  have hx_le_2Lm : x ≤ 2 * (L / (m : ℝ)) := by
    dsimp only [x]; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hnum_le]) hm_pos.le
  have hx_le_quarter : x ≤ 1 / 4 := by linarith only [hx_le_2Lm, hLm]
  let p : unitInterval := ⟨x, hx_nn, by linarith only [hx_le_quarter]⟩
  have hmx : (m : ℝ) * x = L + LL + 5 := mul_div_cancel₀ _ hm_pos.ne'
  have h1mx_pos : 0 < 1 - x := by linarith only [hx_le_quarter]
  have h1mx_le1 : 1 - x ≤ 1 := by linarith only [hx_nn]
  refine ⟨p, ?_, ?_⟩
  · have hbin_eq : (Bin(m - 2, p)).real (Set.Iic 1) =
        (1 - x) ^ (m - 2) + ((m - 2 : ℕ) : ℝ) * x * (1 - x) ^ (m - 3) := by
      rw [binomial_real_Iic_eq_sum (m - 2) 1 p, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
        Nat.choose_one_right, pow_one, one_mul]
      have hsub : m - 2 - 1 = m - 3 := by omega
      rw [hsub]
    have hpow_le : (1 - x) ^ (m - 2) ≤ (1 - x) ^ (m - 3) :=
      pow_le_pow_of_le_one h1mx_pos.le h1mx_le1 (by omega)
    have hm2_le : ((m - 2 : ℕ) : ℝ) * x ≤ L + LL + 5 := by
      have hm2_cast : ((m - 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 2 ≤ m)
      exact (mul_le_mul_of_nonneg_right hm2_cast hx_nn).trans_eq hmx
    have hbin_le1 : (Bin(m - 2, p)).real (Set.Iic 1) ≤ 2 * L * (1 - x) ^ (m - 3) := by
      rw [hbin_eq]
      have hp_nn : 0 ≤ (1 - x) ^ (m - 3) := pow_nonneg h1mx_pos.le _
      have hmul := mul_le_mul_of_nonneg_right hm2_le hp_nn
      have hring : (1 + (L + LL + 5)) * (1 - x) ^ (m - 3) =
          (1 - x) ^ (m - 3) + (L + LL + 5) * (1 - x) ^ (m - 3) := by ring
      have h1 : (1 - x) ^ (m - 2) + ((m - 2 : ℕ) : ℝ) * x * (1 - x) ^ (m - 3) ≤
          (1 + (L + LL + 5)) * (1 - x) ^ (m - 3) := by linarith only [hpow_le, hmul, hring]
      exact h1.trans (mul_le_mul_of_nonneg_right hnum_le hp_nn)
    have hexp_pow : (1 - x) ^ (m - 3) ≤ (m : ℝ)⁻¹ * L⁻¹ * Real.exp (-4) := by
      have h1 : (1 - x) ^ (m - 3) ≤ Real.exp (((m - 3 : ℕ) : ℝ) * (-x)) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ h1mx_pos.le (one_sub_le_exp_neg x) _
      have hexp_arg : ((m - 3 : ℕ) : ℝ) * (-x) ≤ -L - LL - 4 := by
        rw [Nat.cast_sub (by omega : 3 ≤ m)]
        have hring : ((m : ℝ) - (3 : ℕ)) * (-x) = -((m : ℝ) * x) + 3 * x := by
          norm_num; ring
        linarith only [hring, hmx, hx_le_quarter]
      have hexp_split : Real.exp (-L - LL - 4) = (m : ℝ)⁻¹ * L⁻¹ * Real.exp (-4) := by
        have harg : -L - LL - 4 = (-L) + (-LL) + (-4) := by ring
        rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hm_pos,
          Real.exp_neg, Real.exp_log hL_pos]
      exact h1.trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq hexp_split)
    have h3m2 : ((3 * m + 2 : ℕ) : ℝ) ≤ (7 / 2) * (m : ℝ) := by
      have hm4_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      push_cast; linarith only [hm4_real]
    have hexp_neg4 : 7 * Real.exp (-4) ≤ 1 / 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ); linarith only [h]
      have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        have h := Real.exp_nat_mul (1 : ℝ) 4
        have h4 : ((4 : ℕ) : ℝ) * 1 = 4 := by norm_num
        rwa [h4] at h
      have hexp4_ge : (16 : ℝ) ≤ Real.exp 4 := by
        rw [he4]
        exact (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) he1 4)
      rw [Real.exp_neg]
      have hinv : (Real.exp 4)⁻¹ ≤ 1 / 16 := one_div (16 : ℝ) ▸ inv_anti₀ (by norm_num) hexp4_ge
      linarith only [hinv]
    calc
      ((3 * m + 2 : ℕ) : ℝ) * (Bin(m - 2, p)).real (Set.Iic 1)
          ≤ ((7 / 2) * (m : ℝ)) * (2 * L * ((m : ℝ)⁻¹ * L⁻¹ * Real.exp (-4))) :=
            mul_le_mul h3m2
              (hbin_le1.trans (mul_le_mul_of_nonneg_left hexp_pow (by positivity)))
              measureReal_nonneg (by positivity)
      _ = (7 * ((m : ℝ) * (m : ℝ)⁻¹) * (L * L⁻¹)) * Real.exp (-4) := by ring
      _ = 7 * Real.exp (-4) := by
            rw [mul_inv_cancel₀ hm_pos.ne', mul_inv_cancel₀ hL_pos.ne', mul_one, mul_one]
      _ ≤ 1 / 2 := hexp_neg4
  · have h2mx2_le : 2 * (m : ℝ) * x ^ 2 ≤ 1 := by
      have hx2 : x ^ 2 ≤ 4 * (L / (m : ℝ)) ^ 2 :=
        (pow_le_pow_left₀ hx_nn hx_le_2Lm 2).trans_eq (by ring)
      have hid : 2 * (m : ℝ) * (4 * (L / (m : ℝ)) ^ 2) = 8 * (L ^ 2 * (m : ℝ) ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one, div_pow, sq (m : ℝ)]
        have hcancel : (m : ℝ) * (L ^ 2 / ((m : ℝ) * (m : ℝ))) = L ^ 2 * (m : ℝ)⁻¹ := by
          rw [mul_div_assoc', mul_div_mul_left _ _ hm_pos.ne', div_eq_mul_inv]
        calc
          2 * (m : ℝ) * (4 * (L ^ 2 / ((m : ℝ) * (m : ℝ))))
              = 8 * ((m : ℝ) * (L ^ 2 / ((m : ℝ) * (m : ℝ)))) := by ring
          _ = 8 * (L ^ 2 * (m : ℝ)⁻¹) := by rw [hcancel]
      have hmul := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ 2 * (m : ℝ))
      linarith only [hmul, hid, hL2m]
    have hlog_lb : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
      refine (?_ : -x - 2 * x ^ 2 ≤ 1 - (1 - x)⁻¹).trans (Real.one_sub_inv_le_log_of_pos h1mx_pos)
      rw [le_sub_comm, inv_le_iff_one_le_mul₀ h1mx_pos]
      have hexp_id : (1 - (-x - 2 * x ^ 2)) * (1 - x) = 1 + x ^ 2 * (1 - 2 * x) := by ring
      have hnonneg : 0 ≤ x ^ 2 * (1 - 2 * x) :=
        mul_nonneg (sq_nonneg x) (by linarith only [hx_le_quarter])
      linarith only [hexp_id, hnonneg]
    have hm_log : -L - LL - 6 ≤ (m : ℝ) * Real.log (1 - x) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_lb hm_pos.le
      have hring : (m : ℝ) * (-x - 2 * x ^ 2) = -((m : ℝ) * x) - 2 * (m : ℝ) * x ^ 2 := by ring
      linarith only [hmul, hring, hmx, h2mx2_le]
    have hpow_lb : (m : ℝ)⁻¹ * L⁻¹ * Real.exp (-6) ≤ (1 - x) ^ (m - 1) := by
      have hexp_split : Real.exp (-L - LL - 6) = (m : ℝ)⁻¹ * L⁻¹ * Real.exp (-6) := by
        have harg : -L - LL - 6 = (-L) + (-LL) + (-6) := by ring
        rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hm_pos,
          Real.exp_neg, Real.exp_log hL_pos]
      calc
        (m : ℝ)⁻¹ * L⁻¹ * Real.exp (-6)
            = Real.exp (-L - LL - 6) := hexp_split.symm
        _ ≤ Real.exp ((m : ℝ) * Real.log (1 - x)) := Real.exp_le_exp.mpr hm_log
        _ = (1 - x) ^ m := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1mx_pos, mul_comm]
        _ ≤ (1 - x) ^ (m - 1) := pow_le_pow_of_le_one h1mx_pos.le h1mx_le1 (by omega)
    have hL_le_mx : L ≤ (m : ℝ) * x := by linarith only [hmx, hLL_nn]
    calc
      Real.exp (-6) / (m : ℝ)
          = (L * L⁻¹) * (Real.exp (-6) * (m : ℝ)⁻¹) := by
            rw [mul_inv_cancel₀ hL_pos.ne', one_mul, div_eq_mul_inv]
      _ = L * ((m : ℝ)⁻¹ * L⁻¹ * Real.exp (-6)) := by ring
      _ ≤ ((m : ℝ) * x) * (1 - x) ^ (m - 1) :=
            mul_le_mul hL_le_mx hpow_lb (by positivity) (by positivity)
      _ = (m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (m - 1) := rfl

/-- Uniform positive-probability lower bound: there exists an absolute constant `c > 0` such that
for every `m ≥ 3`, the event `τ_2(G) < τ_ℋ(G)` on `G = moonMoserCounterexampleGraph m` occurs with
probability at least `c` under `edgeOrderMeasure G`. -/
theorem exists_pos_prob_tauTwo_lt_tauHam_moonMoser :
    ∃ c > 0, ∀ m ≥ 3,
      c ≤ (edgeOrderMeasure (moonMoserCounterexampleGraph m)).real
        {σ | tauTwo (moonMoserCounterexampleGraph m) σ <
          tauHam (moonMoserCounterexampleGraph m) σ} := by
  classical
  have hasymp : ∀ᶠ m : ℕ in atTop,
      Real.exp (-18) / 48 ≤
        (edgeOrderMeasure (moonMoserCounterexampleGraph m)).real
          {σ | tauTwo (moonMoserCounterexampleGraph m) σ <
            tauHam (moonMoserCounterexampleGraph m) σ} := by
    filter_upwards [eventually_ge_atTop 4, eventually_counterexample_prob_bounds] with
      m hm4 ⟨p, hfail_le, hstar_lb⟩
    let V := Fin (2 * m + 1) ⊕ Fin (2 * m + 1)
    let G := moonMoserCounterexampleGraph m
    let G₁ := counterexampleG₁ m
    let G₂₃ := counterexampleG₂₃ m
    let A₀ := counterexampleA₀ m
    let A₁ := counterexampleA₁ m
    let B₀ := counterexampleB₀ m
    have hG_sup : G₁ ⊔ G₂₃ = G := by
      ext x y
      rcases x with i | j <;> rcases y with i' | j'
      · simp only [sup_adj, or_self, G₁, G₂₃, G, counterexampleG₁, counterexampleG₂₃,
          moonMoserCounterexampleGraph_adj_inl_inl]
      · simp only [sup_adj, G₁, G₂₃, G, counterexampleG₁, counterexampleG₂₃,
          moonMoserCounterexampleGraph_adj_inl_inr]
        exact ⟨fun h hi ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ by omega),
          fun h ↦ if hi : i.val < m then Or.inl ⟨hi, h hi⟩ else Or.inr (by omega)⟩
      · simp only [sup_adj, G₁, G₂₃, G, counterexampleG₁, counterexampleG₂₃,
          moonMoserCounterexampleGraph_adj_inr_inl]
        exact ⟨fun h hi ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ by omega),
          fun h ↦ if hi : i'.val < m then Or.inl ⟨hi, h hi⟩ else Or.inr (by omega)⟩
      · simp only [sup_adj, or_self, G₁, G₂₃, G, counterexampleG₁, counterexampleG₂₃,
          moonMoserCounterexampleGraph_adj_inr_inr]
    have hG_disj : ∀ u v : V, ¬ (G₁.Adj u v ∧ G₂₃.Adj u v) := by
      intro u v ⟨h1, h2⟩
      rcases u with i | j <;> rcases v with i' | j' <;>
        simp only [G₁, G₂₃, counterexampleG₁, counterexampleG₂₃] at h1 h2 <;> omega
    let W₂₃ : Finset V := A₁ ∪ rightPart
    have hW₂₃_card : #W₂₃ = 3 * m + 2 := by
      have hdisj : Disjoint A₁ (rightPart : Finset V) := by
        rw [Finset.disjoint_left]; intro x hxA₁ hxR
        rcases x with i | j
        · exact not_mem_rightPart_inl i hxR
        · exact not_mem_counterexampleA₁_inr m j hxA₁
      rw [Finset.card_union_of_disjoint hdisj, card_counterexampleA₁, card_rightPart]; omega
    have hdeg_G₂₃ : ∀ v ∈ W₂₃, m ≤ deg G₂₃ v := by
      intro v hv
      rw [deg_eq_degree, degree_eq_card_filter]
      rcases v with i | j
      · have hiA₁ : Sum.inl i ∈ A₁ :=
          (Finset.mem_union.mp hv).resolve_right (not_mem_rightPart_inl i)
        have hmi : m ≤ i.val := (mem_counterexampleA₁_inl m i).mp hiA₁
        have hnbr : (Finset.univ.filter fun w ↦ G₂₃.Adj (Sum.inl i) w) = rightPart := by
          ext w; rcases w with i' | j' <;> simp [G₂₃, counterexampleG₂₃, hmi]
        rw [hnbr, card_rightPart]; omega
      · have hnbr : (Finset.univ.filter fun w ↦ G₂₃.Adj (Sum.inr j) w) = A₁ := by
          ext w; rcases w with i' | j'
          · simp [G₂₃, counterexampleG₂₃, A₁]
          · simp [G₂₃, counterexampleG₂₃, A₁]
        rw [hnbr, card_counterexampleA₁]; omega
    let S₂₃ : Set (SimpleGraph V) := {H | H ≤ G₂₃ ∧ ∀ v ∈ W₂₃, 2 ≤ deg H v}
    have hS₂₃_prob : 1 / 2 ≤ (subgraphBinomial G₂₃ p).real S₂₃ := by
      have hlb := subgraphBinomial_all_deg_ge_two_ge G₂₃ p W₂₃ m hdeg_G₂₃
      have hanti := binomial_real_Iic_one_anti p (by omega : m - 2 ≤ m)
      have hmul : (#W₂₃ : ℝ) * (Bin(m, p)).real (Set.Iic 1) ≤ 1 / 2 := by
        rw [hW₂₃_card]
        exact (mul_le_mul_of_nonneg_left hanti (by positivity)).trans hfail_le
      linarith only [hlb, hmul]
    let U_of : Finset V → Finset (SimpleGraph V) := fun S ↦
      Finset.univ.filter fun H₁ ↦
        H₁ ≤ G₁ ∧ (∀ a ∈ A₀, 2 ≤ deg H₁ a) ∧
          (∀ b ∈ S, #(A₀.filter fun a ↦ H₁.Adj a b) = 1) ∧
          (∀ b ∈ B₀ \ S, 2 ≤ #(A₀.filter fun a ↦ H₁.Adj a b))
    have hU_filter_eq : ∀ {S : Finset V}, S ⊆ B₀ → ∀ H₁ ∈ U_of S,
        (B₀.filter fun b ↦ #(A₀.filter fun a ↦ H₁.Adj a b) ≤ 1) = S := by
      intro S hSB₀ H₁ hH₁
      obtain ⟨_, _, hS1, hrest2⟩ := (Finset.mem_filter.mp hH₁).2
      ext b; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hbB₀, hle1⟩ ↦ ?_, fun hbS ↦ ⟨hSB₀ hbS, (hS1 b hbS).le⟩⟩
      by_contra hbnotS
      have hge2 := hrest2 b (Finset.mem_sdiff.mpr ⟨hbB₀, hbnotS⟩)
      omega
    have hU_disj : Set.PairwiseDisjoint ((B₀.powersetCard 3 : Finset (Finset V)) : Set (Finset V))
        U_of := by
      intro S₁ hS₁ S₂ hS₂ hne
      change Disjoint (U_of S₁) (U_of S₂)
      rw [Finset.disjoint_left]
      intro H₁ h1 h2
      exact hne ((hU_filter_eq (Finset.mem_powersetCard.mp hS₁).1 H₁ h1).symm.trans
        (hU_filter_eq (Finset.mem_powersetCard.mp hS₂).1 H₁ h2))
    have hU_prob : ∀ S ∈ B₀.powersetCard 3,
        (Real.exp (-18) / (m : ℝ) ^ 3) * (1 / 2) ≤
          (subgraphBinomial G₁ p).real (U_of S : Set (SimpleGraph V)) := by
      intro S hS_mem
      rcases Finset.mem_powersetCard.mp hS_mem with ⟨hSB₀, hScard⟩
      let G_S := counterexampleG₁Star m S
      let G_R := counterexampleG₁Rest m S
      have hG₁_sup : G_S ⊔ G_R = G₁ := by
        ext x y
        rcases x with i | j <;> rcases y with i' | j' <;>
          simp only [sup_adj, or_self, G_S, G_R, G₁, counterexampleG₁Star, counterexampleG₁Rest,
            counterexampleG₁]
        · exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h2 ↦ ⟨h2.1, h2.2.1⟩),
            fun ⟨hi, hj⟩ ↦ if hmS : Sum.inr j' ∈ S then Or.inl ⟨hi, hj, hmS⟩
              else Or.inr ⟨hi, hj, hmS⟩⟩
        · exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h2 ↦ ⟨h2.1, h2.2.1⟩),
            fun ⟨hi, hj⟩ ↦ if hmS : Sum.inr j ∈ S then Or.inl ⟨hi, hj, hmS⟩
              else Or.inr ⟨hi, hj, hmS⟩⟩
      have hG₁_disj : ∀ u v : V, ¬ (G_S.Adj u v ∧ G_R.Adj u v) := by
        intro u v ⟨h1, h2⟩
        rcases u with i | j <;> rcases v with i' | j' <;>
          simp only [G_S, G_R, counterexampleG₁Star, counterexampleG₁Rest] at h1 h2
        · exact h2.2.2 h1.2.2
        · exact h2.2.2 h1.2.2
      let W_R : Finset V := A₀ ∪ (B₀ \ S)
      have hW_R_card : #W_R = 2 * m - 2 := by
        have hdisj : Disjoint A₀ (B₀ \ S) := by
          rw [Finset.disjoint_left]; intro x hxA₀ hxB
          rcases x with i | j
          · exact not_mem_counterexampleB₀_inl m i (Finset.mem_sdiff.mp hxB).1
          · exact not_mem_counterexampleA₀_inr m j hxA₀
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hSB₀,
          card_counterexampleA₀, card_counterexampleB₀, hScard]; omega
      have hdeg_G_R : ∀ v ∈ W_R, m - 2 ≤ deg G_R v := by
        intro v hv
        rw [deg_eq_degree, degree_eq_card_filter]
        rcases Finset.mem_union.mp hv with hvA₀ | hvBS
        · rcases v with i | j
          · have hi : i.val < m := (mem_counterexampleA₀_inl m i).mp hvA₀
            have hnbr : (Finset.univ.filter fun w ↦ G_R.Adj (Sum.inl i) w) = B₀ \ S := by
              ext w; rcases w with i' | j' <;> simp [G_R, counterexampleG₁Rest, B₀, hi]
            rw [hnbr, Finset.card_sdiff_of_subset hSB₀, card_counterexampleB₀, hScard]; omega
          · exact (not_mem_counterexampleA₀_inr m j hvA₀).elim
        · rcases Finset.mem_sdiff.mp hvBS with ⟨hvB₀, hvnotS⟩
          rcases v with i | j
          · exact (not_mem_counterexampleB₀_inl m i hvB₀).elim
          · have hj : j.val < m + 1 := (mem_counterexampleB₀_inr m j).mp hvB₀
            have hnbr : (Finset.univ.filter fun w ↦ G_R.Adj (Sum.inr j) w) = A₀ := by
              ext w; rcases w with i' | j'
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G_R,
                  counterexampleG₁Rest, A₀, mem_counterexampleA₀_inl]
                exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, hj, hvnotS⟩⟩
              · simp [G_R, counterexampleG₁Rest, A₀]
            rw [hnbr, card_counterexampleA₀]; omega
      let S_S : Set (SimpleGraph V) :=
        {H | H ≤ G_S ∧ ∀ b ∈ S, (by classical exact #(A₀.filter fun a ↦ H.Adj a b)) = 1}
      let S_R : Set (SimpleGraph V) := {H | H ≤ G_R ∧ ∀ v ∈ W_R, 2 ≤ deg H v}
      have hS_R_prob : 1 / 2 ≤ (subgraphBinomial G_R p).real S_R := by
        have hlb := subgraphBinomial_all_deg_ge_two_ge G_R p W_R (m - 2) hdeg_G_R
        have hcard_le : (#W_R : ℝ) ≤ ((3 * m + 2 : ℕ) : ℝ) := by
          rw [hW_R_card]; exact_mod_cast (by omega : 2 * m - 2 ≤ 3 * m + 2)
        have hmul : (#W_R : ℝ) * (Bin(m - 2, p)).real (Set.Iic 1) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right hcard_le measureReal_nonneg).trans hfail_le
        linarith only [hlb, hmul]
      have hS_S_prob : Real.exp (-18) / (m : ℝ) ^ 3 ≤ (subgraphBinomial G_S p).real S_S := by
        have hst := subgraphBinomial_star_ge (by omega : 1 ≤ m) hSB₀ hScard p
        have hcube : Real.exp (-18) / (m : ℝ) ^ 3 ≤
            ((m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (m - 1)) ^ 3 := by
          have hexp18 : Real.exp (-18) / (m : ℝ) ^ 3 = (Real.exp (-6) / (m : ℝ)) ^ 3 := by
            rw [div_pow, ← Real.exp_nat_mul]; congr 2; norm_num
          rw [hexp18]; exact pow_le_pow_left₀ (by positivity) hstar_lb 3
        exact hcube.trans hst
      have hsup_mem : ∀ H_S ∈ S_S, ∀ H_R ∈ S_R, H_S ⊔ H_R ∈ (U_of S : Set (SimpleGraph V)) := by
        rintro H_S ⟨hHS_le, hHS_1⟩ H_R ⟨hHR_le, hHR_2⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hG₁_sup ▸ sup_le_sup hHS_le hHR_le, ?_, ?_, ?_⟩
        · intro a haA₀
          have h2 := hHR_2 a (Finset.mem_union_left _ haA₀)
          rw [deg_eq_degree, degree_eq_card_filter] at h2 ⊢
          exact h2.trans (Finset.card_le_card fun w hw ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inr (Finset.mem_filter.mp hw).2⟩)
        · intro b hbS
          have hno_R : ∀ a ∈ A₀, ¬ H_R.Adj a b := by
            intro a ha hadj
            have hGR := hHR_le hadj
            rcases a with i | j
            · rcases b with i' | j'
              · exact not_mem_counterexampleB₀_inl m i' (hSB₀ hbS)
              · exact hGR.2.2 hbS
            · exact not_mem_counterexampleA₀_inr m j ha
          have h1_b : #(A₀.filter fun a ↦ H_S.Adj a b) = 1 := by convert hHS_1 b hbS
          have hfilt : (A₀.filter fun a ↦ (H_S ⊔ H_R).Adj a b) =
              (A₀.filter fun a ↦ H_S.Adj a b) := by
            ext a; simp only [Finset.mem_filter, sup_adj]
            exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h.resolve_right (hno_R a ha)⟩, fun ⟨ha, h⟩ ↦ ⟨ha, Or.inl h⟩⟩
          convert (congrArg Finset.card hfilt).trans h1_b
        · intro b hbBS
          have h2 := hHR_2 b (Finset.mem_union_right _ hbBS)
          rw [deg_eq_degree, degree_eq_card_filter] at h2
          have hsub : (Finset.univ.filter fun w ↦ H_R.Adj b w) ⊆
              A₀.filter fun a ↦ (H_S ⊔ H_R).Adj a b := by
            intro w hw
            have hadj : H_R.Adj b w := (Finset.mem_filter.mp hw).2
            have hGR := hHR_le hadj
            have hwA₀ : w ∈ A₀ := by
              rcases b with i | j
              · exact (not_mem_counterexampleB₀_inl m i (Finset.mem_sdiff.mp hbBS).1).elim
              · rcases w with i' | j'
                · exact (mem_counterexampleA₀_inl m i').mpr hGR.1
                · exact False.elim hGR
            exact Finset.mem_filter.mpr ⟨hwA₀, Or.inr hadj.symm⟩
          convert h2.trans (Finset.card_le_card hsub)
      exact (mul_le_mul hS_S_prob hS_R_prob (by positivity) measureReal_nonneg).trans
        (subgraphBinomial_disjoint_sup_le hG₁_sup hG₁_disj p
          (fun _ h ↦ h.1) (fun _ h ↦ h.1)
          (fun H hH ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hH)).2.1) hsup_mem)
    let U_all : Finset (SimpleGraph V) := (B₀.powersetCard 3).biUnion U_of
    have hU_all_le : ∀ H₁ ∈ U_all, H₁ ≤ G₁ := fun H₁ hH₁ ↦ by
      rcases Finset.mem_biUnion.mp hH₁ with ⟨_, _, hHS⟩; exact (Finset.mem_filter.mp hHS).2.1
    have hU_all_prob : Real.exp (-18) / 24 ≤
        (subgraphBinomial G₁ p).real (U_all : Set (SimpleGraph V)) := by
      rw [subgraphBinomial_real_eq_sum G₁ p U_all hU_all_le, Finset.sum_biUnion hU_disj]
      have hterm : ∀ S ∈ B₀.powersetCard 3,
          (Real.exp (-18) / (m : ℝ) ^ 3) * (1 / 2) ≤
            ∑ H₁ ∈ U_of S,
              (p : ℝ) ^ edgeCount H₁ * (1 - (p : ℝ)) ^ (edgeCount G₁ - edgeCount H₁) := by
        intro S hS
        rw [← subgraphBinomial_real_eq_sum G₁ p (U_of S)
          (fun H hH ↦ (Finset.mem_filter.mp hH).2.1)]
        exact hU_prob S hS
      have hcard_pc : (#(B₀.powersetCard 3) : ℝ) = ((m + 1).choose 3 : ℝ) := by
        rw [Finset.card_powersetCard, card_counterexampleB₀]
      have hchoose_lb := cube_div_twelve_le_choose_three (by omega : 2 ≤ m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      calc
        Real.exp (-18) / 24
            = ((m : ℝ) ^ 3 / 12) * ((Real.exp (-18) / (m : ℝ) ^ 3) * (1 / 2)) := by
              have hm3_ne : (m : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hm_pos.ne'
              calc
                Real.exp (-18) / 24 =
                    Real.exp (-18) * ((m : ℝ) ^ 3 * ((m : ℝ) ^ 3)⁻¹) / 24 := by
                  rw [mul_inv_cancel₀ hm3_ne, mul_one]
                _ = ((m : ℝ) ^ 3 / 12) * ((Real.exp (-18) / (m : ℝ) ^ 3) * (1 / 2)) := by ring
        _ ≤ (#(B₀.powersetCard 3) : ℝ) * ((Real.exp (-18) / (m : ℝ) ^ 3) * (1 / 2)) := by
              rw [hcard_pc]; exact mul_le_mul_of_nonneg_right hchoose_lb (by positivity)
        _ = ∑ _S ∈ B₀.powersetCard 3, (Real.exp (-18) / (m : ℝ) ^ 3) * (1 / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm
    have htarget_mem : ∀ H₁ ∈ (U_all : Set (SimpleGraph V)), ∀ H₂₃ ∈ S₂₃,
        H₁ ⊔ H₂₃ ∈ counterexampleTargetSet m := by
      intro H₁ hH₁ H₂₃ ⟨hH₂₃_le, hH₂₃_deg⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hH₁) with ⟨S, hS_mem, hH₁S⟩
      rcases Finset.mem_powersetCard.mp hS_mem with ⟨hSB₀, hScard⟩
      obtain ⟨hH₁_le, hH₁_A₀, hH₁_S, _⟩ := (Finset.mem_filter.mp hH₁S).2
      have hHG : H₁ ⊔ H₂₃ ≤ G := hG_sup ▸ sup_le_sup hH₁_le hH₂₃_le
      have hmin : 2 ≤ minDeg (H₁ ⊔ H₂₃) := by
        rw [minDeg_eq_minDegree]
        have hdeg_all : ∀ v : V, 2 ≤ (H₁ ⊔ H₂₃).degree v := by
          intro v; rw [degree_eq_card_filter]
          rcases v with i | j
          · by_cases hi : i.val < m
            · have h2 := hH₁_A₀ (Sum.inl i) ((mem_counterexampleA₀_inl m i).mpr hi)
              rw [deg_eq_degree, degree_eq_card_filter] at h2
              exact h2.trans (Finset.card_le_card fun w hw ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inl (Finset.mem_filter.mp hw).2⟩)
            · have h2 := hH₂₃_deg (Sum.inl i)
                (Finset.mem_union_left _ ((mem_counterexampleA₁_inl m i).mpr (by omega)))
              rw [deg_eq_degree, degree_eq_card_filter] at h2
              exact h2.trans (Finset.card_le_card fun w hw ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inr (Finset.mem_filter.mp hw).2⟩)
          · have h2 := hH₂₃_deg (Sum.inr j) (Finset.mem_union_right _ (mem_rightPart_inr j))
            rw [deg_eq_degree, degree_eq_card_filter] at h2
            exact h2.trans (Finset.card_le_card fun w hw ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, Or.inr (Finset.mem_filter.mp hw).2⟩)
        have : Nonempty V := ⟨Sum.inl ⟨0, by omega⟩⟩
        obtain ⟨vmin, _⟩ := (H₁ ⊔ H₂₃).exists_minimal_degree_vertex
        have h1 := (H₁ ⊔ H₂₃).minDegree_le_degree vmin; have h2 := hdeg_all vmin; omega
      have hno_G₂₃_A₀ : ∀ a ∈ A₀, ∀ b : V, ¬ H₂₃.Adj a b := by
        intro a ha b hadj
        have h23 := hH₂₃_le hadj
        rcases a with i | j
        · have hi := (mem_counterexampleA₀_inl m i).mp ha
          rcases b with i' | j'
          · simp only [G₂₃, counterexampleG₂₃] at h23
          · simp only [G₂₃, counterexampleG₂₃] at h23; omega
        · exact not_mem_counterexampleA₀_inr m j ha
      have hlt_cnt : edgeCount (H₁ ⊔ H₂₃) < edgeCount G := by
        obtain ⟨b₀, hb₀S⟩ := Finset.card_pos.mp (by omega : 0 < #S)
        have hnot_sub : ¬ (A₀ ⊆ A₀.filter fun a ↦ H₁.Adj a b₀) := fun hsub ↦ by
          have hc := Finset.card_le_card hsub
          rw [hH₁_S b₀ hb₀S, card_counterexampleA₀] at hc; omega
        rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
        obtain ⟨a₀, ha₀A₀, hnot_filt⟩ := hnot_sub
        have hnot_sup : ¬ (H₁ ⊔ H₂₃).Adj a₀ b₀ := by
          rw [sup_adj]
          exact not_or.mpr ⟨fun hadj ↦ hnot_filt (Finset.mem_filter.mpr ⟨ha₀A₀, hadj⟩),
            hno_G₂₃_A₀ a₀ ha₀A₀ b₀⟩
        have hadj_G : G.Adj a₀ b₀ := by
          rcases a₀ with i | j
          · rcases b₀ with i' | j'
            · exact (not_mem_counterexampleB₀_inl m i' (hSB₀ hb₀S)).elim
            · exact fun _ ↦ (mem_counterexampleB₀_inr m j').mp (hSB₀ hb₀S)
          · exact (not_mem_counterexampleA₀_inr m j ha₀A₀).elim
        rw [edgeCount_def, edgeCount_def]
        refine Finset.card_lt_card ⟨edgeFin_mono hHG, fun hsub ↦ hnot_sup ?_⟩
        have hmem : s(a₀, b₀) ∈ edgeFin G := mem_edgeFin_iff.mpr hadj_G
        exact (mem_edgeFin_iff (G := H₁ ⊔ H₂₃)).mp (hsub hmem)
      have h3_low : 3 ≤ #(B₀.filter fun b ↦ #(A₀.filter fun a ↦ (H₁ ⊔ H₂₃).Adj a b) ≤ 1) := by
        have hfilt_eq : (B₀.filter fun b ↦ #(A₀.filter fun a ↦ (H₁ ⊔ H₂₃).Adj a b) ≤ 1) =
            (B₀.filter fun b ↦ #(A₀.filter fun a ↦ H₁.Adj a b) ≤ 1) := by
          congr 1 with b
          have hinner : (A₀.filter fun a ↦ (H₁ ⊔ H₂₃).Adj a b) =
              (A₀.filter fun a ↦ H₁.Adj a b) := by
            ext a; simp only [Finset.mem_filter, sup_adj]
            exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h.resolve_right (hno_G₂₃_A₀ a ha b)⟩,
              fun ⟨ha, h⟩ ↦ ⟨ha, Or.inl h⟩⟩
          rw [hinner]
        rw [hfilt_eq, hU_filter_eq hSB₀ H₁ hH₁S, hScard]
      exact mem_counterexampleTargetSet_iff.mpr ⟨hHG, hmin, hlt_cnt, h3_low⟩
    have hprod_G := subgraphBinomial_disjoint_sup_le hG_sup hG_disj p
      (fun H hH ↦ hU_all_le H (Finset.mem_coe.mp hH))
      (fun (_ : SimpleGraph V) (h : _ ∈ S₂₃) ↦ h.1)
      (fun H h ↦ (mem_counterexampleTargetSet_iff.mp h).1)
      htarget_mem
    exact (calc
      Real.exp (-18) / 48 = (Real.exp (-18) / 24) * (1 / 2) := by ring
      _ ≤ (subgraphBinomial G₁ p).real (U_all : Set (SimpleGraph V)) *
            (subgraphBinomial G₂₃ p).real S₂₃ :=
            mul_le_mul hU_all_prob hS₂₃_prob (by positivity) measureReal_nonneg
      _ ≤ (subgraphBinomial G p).real (counterexampleTargetSet m) := hprod_G).trans
        (subgraphBinomial_le_edgeOrderMeasure_tauTwo_lt_tauHam p)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hasymp
  let prob : ℕ → ℝ := fun m ↦
    (edgeOrderMeasure (moonMoserCounterexampleGraph m)).real
      {σ | tauTwo (moonMoserCounterexampleGraph m) σ <
        tauHam (moonMoserCounterexampleGraph m) σ}
  let cands : Finset ℝ := insert (Real.exp (-18) / 48) ((Finset.Ico 3 M₀).image prob)
  let c : ℝ := cands.min' (Finset.insert_nonempty _ _)
  have hc_pos : 0 < c := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · positivity
    · rcases Finset.mem_image.mp hx_img with ⟨m, hm_ico, rfl⟩
      exact tauTwo_lt_tauHam_moonMoserCounterexample m (Finset.mem_Ico.mp hm_ico).1
  refine ⟨c, hc_pos, fun m hm3 ↦ ?_⟩
  by_cases hmM : m < M₀
  · exact Finset.min'_le cands (prob m)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem prob (Finset.mem_Ico.mpr ⟨hm3, hmM⟩)))
  · exact (Finset.min'_le cands _ (Finset.mem_insert_self _ _)).trans (hM₀ m (by omega))

/-- Along the sequence `moonMoserCounterexampleGraph m` (`n = 2 * m + 1`, `δ(G) = (n + 1) / 2`),
the hitting-time coincidence `τ_2(G) = τ_ℋ(G)` does not hold with high probability. -/
theorem not_whp_tauTwo_eq_tauHam_moonMoser :
    ¬ Whp (fun m ↦ edgeOrderMeasure (moonMoserCounterexampleGraph m))
      (fun m ↦ {σ | tauTwo (moonMoserCounterexampleGraph m) σ =
        tauHam (moonMoserCounterexampleGraph m) σ}) := by
  intro hwhp
  rw [whp_def] at hwhp
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_prob_tauTwo_lt_tauHam_moonMoser
  have hev : ∀ᶠ m : ℕ in atTop,
      1 - c < (edgeOrderMeasure (moonMoserCounterexampleGraph m)).real
        {σ | tauTwo (moonMoserCounterexampleGraph m) σ =
          tauHam (moonMoserCounterexampleGraph m) σ} :=
    hwhp.eventually (Ioi_mem_nhds (by linarith only [hc_pos]))
  obtain ⟨m, hm3, hgt⟩ := (eventually_ge_atTop 3 |>.and hev).exists
  let G := moonMoserCounterexampleGraph m
  have _ := isProbabilityMeasure_edgeOrderMeasure G
  let E_eq : Set (Equiv.Perm (edgeFin G)) := {σ | tauTwo G σ = tauHam G σ}
  let E_lt : Set (Equiv.Perm (edgeFin G)) := {σ | tauTwo G σ < tauHam G σ}
  have hdisj : Disjoint E_eq E_lt := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.ne h1
  have hsum_le : (edgeOrderMeasure G).real E_eq + (edgeOrderMeasure G).real E_lt ≤ 1 := by
    rw [← measureReal_union hdisj (Set.toFinite _).measurableSet]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have hlt_ge : c ≤ (edgeOrderMeasure G).real E_lt := hc_le m hm3
  change 1 - c < (edgeOrderMeasure G).real E_eq at hgt
  linarith only [hgt, hlt_ge, hsum_le]

end UniformPositiveProbability

/-! ### 6. Concluding Open Problems on Regular Balanced Bipartite Graphs -/

section ConcludingProblems

universe u

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinProblems {V : Type*} [Fintype V]
    (G : SimpleGraph V) : MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-- Open question asking whether there exists a positive sublinear degree margin `g(n) = o(n)`
above `n / 2` such that every sequence of regular balanced bipartite graphs on `2n` vertices with
degree at least `n / 2 + g(n)` satisfies `τ_2(G) = τ_ℋ(G)` with high probability. -/
@[expose]
def RegularSublinearMarginProblem : Prop :=
  ∃ g : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 0 < g n) ∧
    Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds 0) ∧
    ∀ (V : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
      (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) (d : ℕ → ℕ),
      (∀ᶠ n : ℕ in atTop, IsBalancedBipartite (G n) (A n) (B n) n) →
      (∀ᶠ n : ℕ in atTop, (by classical exact (G n).IsRegularOfDegree (d n))) →
      (∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 + g n ≤ (d n : ℝ)) →
      Whp (fun n ↦ edgeOrderMeasure (G n))
        (fun n ↦ {σ | tauTwo (G n) σ = tauHam (G n) σ})

/-- Definitional expansion of `RegularSublinearMarginProblem`. -/
theorem regularSublinearMarginProblem_def :
    RegularSublinearMarginProblem.{u} =
      (∃ g : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 0 < g n) ∧
        Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds 0) ∧
        ∀ (V : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
          (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) (d : ℕ → ℕ),
          (∀ᶠ n : ℕ in atTop, IsBalancedBipartite (G n) (A n) (B n) n) →
          (∀ᶠ n : ℕ in atTop, (by classical exact (G n).IsRegularOfDegree (d n))) →
          (∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 + g n ≤ (d n : ℝ)) →
          Whp (fun n ↦ edgeOrderMeasure (G n))
            (fun n ↦ {σ | tauTwo (G n) σ = tauHam (G n) σ})) := rfl

@[simp]
theorem regularSublinearMarginProblem_iff :
    RegularSublinearMarginProblem.{u} ↔
      ∃ g : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 0 < g n) ∧
        Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds 0) ∧
        ∀ (V : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
          (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) (d : ℕ → ℕ),
          (∀ᶠ n : ℕ in atTop, IsBalancedBipartite (G n) (A n) (B n) n) →
          (∀ᶠ n : ℕ in atTop, (by classical exact (G n).IsRegularOfDegree (d n))) →
          (∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 + g n ≤ (d n : ℝ)) →
          Whp (fun n ↦ edgeOrderMeasure (G n))
            (fun n ↦ {σ | tauTwo (G n) σ = tauHam (G n) σ}) := Iff.rfl

/-- Open question asking whether every sequence of regular balanced bipartite graphs on `2n`
vertices with degree at least `(n + 1) / 2` satisfies `τ_2(G) = τ_ℋ(G)` with high probability. -/
@[expose]
def RegularMoonMoserProblem : Prop :=
  ∀ (V : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) (d : ℕ → ℕ),
    (∀ᶠ n : ℕ in atTop, IsBalancedBipartite (G n) (A n) (B n) n) →
    (∀ᶠ n : ℕ in atTop, (by classical exact (G n).IsRegularOfDegree (d n))) →
    (∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / 2 ≤ (d n : ℝ)) →
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ | tauTwo (G n) σ = tauHam (G n) σ})

/-- Definitional expansion of `RegularMoonMoserProblem`. -/
theorem regularMoonMoserProblem_def :
    RegularMoonMoserProblem.{u} =
      (∀ (V : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
        (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) (d : ℕ → ℕ),
        (∀ᶠ n : ℕ in atTop, IsBalancedBipartite (G n) (A n) (B n) n) →
        (∀ᶠ n : ℕ in atTop, (by classical exact (G n).IsRegularOfDegree (d n))) →
        (∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / 2 ≤ (d n : ℝ)) →
        Whp (fun n ↦ edgeOrderMeasure (G n))
          (fun n ↦ {σ | tauTwo (G n) σ = tauHam (G n) σ})) := rfl

@[simp]
theorem regularMoonMoserProblem_iff :
    RegularMoonMoserProblem.{u} ↔
      ∀ (V : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
        (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) (d : ℕ → ℕ),
        (∀ᶠ n : ℕ in atTop, IsBalancedBipartite (G n) (A n) (B n) n) →
        (∀ᶠ n : ℕ in atTop, (by classical exact (G n).IsRegularOfDegree (d n))) →
        (∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / 2 ≤ (d n : ℝ)) →
        Whp (fun n ↦ edgeOrderMeasure (G n))
          (fun n ↦ {σ | tauTwo (G n) σ = tauHam (G n) σ}) := Iff.rfl

/-- An affirmative answer to `RegularMoonMoserProblem` implies an affirmative answer to
`RegularSublinearMarginProblem` with constant margin `g(n) = 1 / 2`. -/
theorem regularSublinearMarginProblem_of_regularMoonMoserProblem
    (h : RegularMoonMoserProblem.{u}) : RegularSublinearMarginProblem.{u} := by
  refine ⟨fun _ ↦ 1 / 2, Eventually.of_forall fun _ ↦ by norm_num,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
  intro V _ _ G A B d hbal hreg hdeg
  exact h V G A B d hbal hreg (hdeg.mono fun n hn ↦ by linarith only [hn])

end ConcludingProblems

end Papers.arxiv_2606_11992
