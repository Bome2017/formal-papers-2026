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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2606_11992.Defs
public import Papers.arxiv_2606_11992.RandomModels

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2606_11992.BinomialChebyshev
import Papers.arxiv_2606_11992.HittingTimeWindow
import Papers.arxiv_2606_11992.HypergeometricTail
import Papers.arxiv_2606_11992.Inequalities
import Papers.arxiv_2606_11992.MainTheorem
import Papers.arxiv_2606_11992.TwoFactors
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Sharp Threshold for Hamiltonicity in Random Subgraphs of Bipartite Dirac Graphs

This module formalizes Corollary 1.3 of arXiv:2606.11992v1 (*On the
hitting time of Hamiltonicity in bipartite Dirac graphs*, Yiting Wang):

1. **Disjoint-neighborhood degree product**: `subgraphBinomial_subset_deg_ge_two_real_eq_prod`
   factors `ℙ(∀ v ∈ S, deg_{G_p}(v) ≥ 2)` over any subset `S` inside one side of a balanced
   bipartite graph `G`.
2. **Upper and lower sharp thresholds** (Corollary 1.3):
   For a balanced bipartite graph `G` on `2n` vertices with `δ(G) ≥ (1/2 + ε) n` (`ε > 0`):
   * If `p ≥ (log n + log log n + ω(1)) / δ(G)`, then `G_p` is Hamiltonian with high probability
     (deduced from `τ_2(G) = τ_ℋ(G)` whp via the Chebyshev window transfer and
     `subgraphBinomial_mono_of_monotone`);
   * If `p ≤ (log n + log log n - ω(1)) / δ(G)` and `G` has at least `β n` vertices of degree
     `δ(G)` (`β > 0`), then `G_p` is non-Hamiltonian with high probability.

## Main declarations

* `Papers.«arxiv-2606.11992».subgraphBinomial_subset_deg_ge_two_real_eq_prod`: product formula for
  `ℙ(∀ v ∈ S, 2 ≤ deg_{G_p}(v))` on one part of a balanced bipartite graph.
* `Papers.«arxiv-2606.11992».eps_le_half_of_eventually_balanced_dirac`: automatic upper bound
  `ε ≤ 1 / 2` from the balanced bipartite degree bound `δ(G) ≤ n`.
* `Papers.«arxiv-2606.11992».sharp_threshold_hamiltonian`,
  `Papers.«arxiv-2606.11992».sharp_threshold_not_hamiltonian`,
  `Papers.«arxiv-2606.11992».sharp_threshold`,
  `Papers.«arxiv-2606.11992».sharp_threshold_completeBipartite`: Corollary 1.3
  and its `K_{n, n}` non-vacuity instantiation.

## Source correspondence

* `arxiv__1_.tex`: Corollary 1.3 (lines 231–236) and its proof
  (Section 3.5, lines 798–820).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Disjoint-Neighborhood Degree Factorization -/

section DisjointNeighborhoods

/-- In a balanced bipartite graph `G` with parts `(A, B)`, for any subset `S ⊆ A`, the probability
under `subgraphBinomial G p` that every vertex in `S` has degree at least `2` factors as the
product over `v ∈ S` of `1 - ℙ(Bin(deg_G(v), p) ≤ 1)`. -/
theorem subgraphBinomial_subset_deg_ge_two_real_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) {S : Finset V} (hSA : S ⊆ A) (p : unitInterval) :
    (subgraphBinomial G p).real {H : SimpleGraph V | ∀ v ∈ S, 2 ≤ deg H v} =
      ∏ v ∈ S, (1 - (Bin(deg G v, p)).real (Set.Iic 1)) := by
  classical
  have : Countable V := inferInstance
  have _ := isProbabilityMeasure_subgraphBinomial G p
  have _ : IsProbabilityMeasure (setBer(G.edgeSet, p)) := inferInstance
  let Ia : V → Finset (Sym2 V) := fun a ↦ (edgeFin G).filter fun e ↦ a ∈ e
  let degIn : Finset (Sym2 V) → Set (Sym2 V) → ℕ :=
    fun F U ↦ ∑ e ∈ F, if e ∈ U then 1 else 0
  let H_E : Set (Sym2 V) → SimpleGraph V :=
    fun E ↦ SimpleGraph.fromEdgeSet (E ∩ G.edgeSet)
  have hmeas_degIn : ∀ F : Finset (Sym2 V), Measurable (degIn F) := fun F ↦
    Finset.measurable_sum F fun e _ ↦
      Measurable.ite (measurableSet_mem e) measurable_const measurable_const
  have hm_HE : Measurable H_E :=
    measurable_fromEdgeSet.comp (measurable_inter_const G.edgeSet)
  have hmap_HE : (setBer(G.edgeSet, p)).map H_E = subgraphBinomial G p := by
    have hcomp : H_E = SimpleGraph.fromEdgeSet ∘ (fun E : Set (Sym2 V) ↦ E ∩ G.edgeSet) := rfl
    rw [hcomp, ← Measure.map_map measurable_fromEdgeSet (measurable_inter_const G.edgeSet),
      map_inter_setBernoulli, Set.inter_self, subgraphBinomial_def]
  have hdeg_eq : ∀ (E : Set (Sym2 V)) (a : V), deg (H_E E) a = degIn (Ia a) E := by
    intro E a
    dsimp only [degIn]
    rw [← Finset.card_filter, deg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ s(a, w)) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      dsimp only [H_E] at hw
      rw [SimpleGraph.fromEdgeSet_adj] at hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_edgeFin_iff.mpr hw.1.2, Sym2.mem_mk_left a w⟩, hw.1.1⟩
    · intro w₁ _ w₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    · intro e he
      obtain ⟨heIa, heE⟩ := Finset.mem_filter.mp he
      obtain ⟨heG, hae⟩ := Finset.mem_filter.mp heIa
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hae
      have hadj : G.Adj a w := mem_edgeFin_iff.mp heG
      refine ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, rfl⟩
      dsimp only [H_E]
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨heE, hadj⟩, G.ne_of_adj hadj⟩
  have hdegIn_inter : ∀ (F : Finset (Sym2 V)) (U E : Set (Sym2 V)),
      (F : Set (Sym2 V)) ⊆ U → degIn F (E ∩ U) = degIn F E := by
    intro F U E hFU
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heU : e ∈ U := hFU (Finset.mem_coe.mpr he)
    simp [heU]
  have hsingle : ∀ a : V,
      (setBer(G.edgeSet, p)).real {E : Set (Sym2 V) | 2 ≤ degIn (Ia a) E} =
        1 - (Bin(deg G a, p)).real (Set.Iic 1) := by
    intro a
    have hpre : H_E ⁻¹' {H : SimpleGraph V | 2 ≤ deg H a} =
        {E : Set (Sym2 V) | 2 ≤ degIn (Ia a) E} := by
      ext E; simp [hdeg_eq E a]
    have h1 : (subgraphBinomial G p).real {H : SimpleGraph V | 2 ≤ deg H a} =
        (setBer(G.edgeSet, p)).real {E : Set (Sym2 V) | 2 ≤ degIn (Ia a) E} := by
      rw [← hmap_HE, measureReal_def,
        Measure.map_apply hm_HE (Set.toFinite _).measurableSet, ← measureReal_def, hpre]
    rw [← h1]
    have hadd := measureReal_add_measureReal_compl (μ := subgraphBinomial G p)
      (s := {H : SimpleGraph V | 2 ≤ deg H a}) (Set.toFinite _).measurableSet
    rw [probReal_univ] at hadd
    have hcompl_eq : {H : SimpleGraph V | 2 ≤ deg H a}ᶜ =
        {H : SimpleGraph V | deg H a ≤ 1} := by
      ext H; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega
    rw [hcompl_eq, subgraphBinomial_deg_le_real_eq G p a 1] at hadd
    linarith only [hadd]
  have hIa_disj : ∀ {u w : V}, u ∈ A → w ∈ A → u ≠ w → Disjoint (Ia u) (Ia w) := by
    intro u w hu hw huw
    rw [Finset.disjoint_left]
    intro e heu hew
    obtain ⟨heG, hue⟩ := Finset.mem_filter.mp heu
    obtain ⟨_, hwe⟩ := Finset.mem_filter.mp hew
    induction e using Sym2.ind with | _ x y =>
    have hadj : G.Adj x y := mem_edgeFin_iff.mp heG
    simp only [Sym2.mem_iff] at hue hwe
    rcases hue with rfl | rfl <;> rcases hwe with rfl | rfl
    · exact huw rfl
    · exact hbal.not_adj_left hu hw hadj
    · exact hbal.not_adj_left hw hu hadj
    · exact huw rfl
  have hind_S : ∀ T ⊆ A,
      (setBer(G.edgeSet, p)).real {E : Set (Sym2 V) | ∀ v ∈ T, 2 ≤ degIn (Ia v) E} =
        ∏ v ∈ T, (1 - (Bin(deg G v, p)).real (Set.Iic 1)) := by
    intro T hTA
    induction T using Finset.induction_on with
    | empty => simp [probReal_univ]
    | @insert a S' ha ih =>
      have haA : a ∈ A := hTA (Finset.mem_insert_self a S')
      have hS'A : S' ⊆ A := fun x hx ↦ hTA (Finset.mem_insert_of_mem hx)
      let reg : Set (Sym2 V) := ((S'.biUnion Ia : Finset (Sym2 V)) : Set (Sym2 V))
      have hdisj_reg : Disjoint ((Ia a : Finset (Sym2 V)) : Set (Sym2 V)) reg :=
        Finset.disjoint_coe.mpr ((Finset.disjoint_biUnion_right (Ia a) S' Ia).mpr fun b hb ↦
          hIa_disj haA (hS'A hb) (fun h ↦ ha (h ▸ hb)))
      have hind : IndepFun (fun E : Set (Sym2 V) ↦ E ∩ (Ia a : Set (Sym2 V)))
          (fun E : Set (Sym2 V) ↦ E ∩ reg) setBer(G.edgeSet, p) :=
        indepFun_inter_setBernoulli G.edgeSet p hdisj_reg
      let s₁ : Set (Set (Sym2 V)) := {U : Set (Sym2 V) | 2 ≤ degIn (Ia a) U}
      let s₂ : Set (Set (Sym2 V)) := {U : Set (Sym2 V) | ∀ b ∈ S', 2 ≤ degIn (Ia b) U}
      have hs₁ : MeasurableSet s₁ :=
        (MeasurableSet.of_discrete (s := {k : ℕ | 2 ≤ k})).preimage (hmeas_degIn (Ia a))
      have hs₂ : MeasurableSet s₂ := by
        have heq : s₂ = ⋂ b ∈ S', {U : Set (Sym2 V) | 2 ≤ degIn (Ia b) U} := by
          ext U; simp [s₂]
        rw [heq]
        exact MeasurableSet.biInter S'.countable_toSet fun b _ ↦
          (MeasurableSet.of_discrete (s := {k : ℕ | 2 ≤ k})).preimage (hmeas_degIn (Ia b))
      have hpre₁ : (fun E : Set (Sym2 V) ↦ E ∩ (Ia a : Set (Sym2 V))) ⁻¹' s₁ =
          {E : Set (Sym2 V) | 2 ≤ degIn (Ia a) E} := by
        ext E
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, s₁, hdegIn_inter (Ia a) _ E Set.Subset.rfl]
      have hpre₂ : (fun E : Set (Sym2 V) ↦ E ∩ reg) ⁻¹' s₂ =
          {E : Set (Sym2 V) | ∀ b ∈ S', 2 ≤ degIn (Ia b) E} := by
        ext E
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, s₂]
        refine forall₂_congr fun b hb ↦ ?_
        rw [hdegIn_inter (Ia b) reg E
          (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem Ia hb))]
      have hinter_eq : {E : Set (Sym2 V) | ∀ v ∈ insert a S', 2 ≤ degIn (Ia v) E} =
          ((fun E : Set (Sym2 V) ↦ E ∩ (Ia a : Set (Sym2 V))) ⁻¹' s₁) ∩
            ((fun E : Set (Sym2 V) ↦ E ∩ reg) ⁻¹' s₂) := by
        rw [hpre₁, hpre₂]
        ext E
        simp
      have hmul := hind.measure_inter_preimage_eq_mul s₁ s₂ hs₁ hs₂
      rw [hinter_eq, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hpre₁, hpre₂, hsingle a, ih hS'A, Finset.prod_insert ha]
  have hpre_S : H_E ⁻¹' {H : SimpleGraph V | ∀ v ∈ S, 2 ≤ deg H v} =
      {E : Set (Sym2 V) | ∀ v ∈ S, 2 ≤ degIn (Ia v) E} := by
    ext E; simp [hdeg_eq E]
  rw [← hmap_HE, measureReal_def,
    Measure.map_apply hm_HE (Set.toFinite _).measurableSet, ← measureReal_def, hpre_S]
  exact hind_S S hSA

end DisjointNeighborhoods

/-! ### 3. Degree, Process, and Binomial Tail Helpers -/

section ThresholdHelpers

private lemma minDeg_le_deg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    minDeg G ≤ deg G v := by
  classical
  rw [minDeg_eq_minDegree, deg_eq_degree]
  exact G.minDegree_le_degree v

private lemma exists_minDeg_vertex {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ v, minDeg G = deg G v := by
  classical
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  exact ⟨v, by rw [minDeg_eq_minDegree, deg_eq_degree]; exact hv⟩

private lemma minDeg_mono {V : Type*} [Fintype V] {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) :
    minDeg H₁ ≤ minDeg H₂ := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨v, _⟩ := H₂.exists_minimal_degree_vertex
    have h1 : H₁.minDegree ≤ H₁.degree v := H₁.minDegree_le_degree v
    have h2 : H₁.degree v ≤ H₂.degree v := H₁.degree_le_of_le h
    change H₁.minDegree ≤ H₂.minDegree; omega
  · rw [not_nonempty_iff] at hne
    simp [minDeg_eq_minDegree, SimpleGraph.minDegree]

private lemma processGraph_edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Equiv.Perm (edgeFin G)) : processGraph G σ (edgeCount G) = G := by
  ext u v
  rw [processGraph_def, SimpleGraph.fromEdgeSet_adj]
  refine ⟨fun ⟨⟨i, _, he⟩, _⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · have hmem : (σ ((edgeFinEquiv G).symm i) : Sym2 V) ∈ edgeFin G := Subtype.coe_prop _
    rwa [he, mem_edgeFin_iff, SimpleGraph.mem_edgeSet] at hmem
  · let e : edgeFin G := ⟨s(u, v), mem_edgeFin_iff.mpr hadj⟩
    exact ⟨⟨edgeFinEquiv G (σ.symm e), (edgeFinEquiv G (σ.symm e)).isLt, by simp [e]⟩,
      G.ne_of_adj hadj⟩

private lemma tauTwo_le_of_minDeg_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Equiv.Perm (edgeFin G)) {m : ℕ} (hm : m ≤ edgeCount G)
    (hmin : 2 ≤ minDeg (processGraph G σ m)) : tauTwo G σ ≤ m := by
  classical
  let decP : DecidablePred (fun t ↦ t ≤ edgeCount G ∧
      (fun H ↦ 2 ≤ minDeg H) (processGraph G σ t)) :=
    fun a ↦ @instDecidableAnd _ _ (a.decLe _) (Classical.propDecidable _)
  rw [tauTwo_def, hittingTime_def]
  split_ifs with hex
  · exact @Nat.find_le _ _ decP hex ⟨hm, hmin⟩
  · exact (hex ⟨m, hm, hmin⟩).elim

private lemma isHamiltonian_of_tauHam_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) (σ : Equiv.Perm (edgeFin G))
    {m : ℕ} (htau : tauHam G σ ≤ m) : (processGraph G σ m).IsHamiltonian := by
  classical
  rw [tauHam_def, hittingTime_def] at htau
  split_ifs at htau with hex
  · exact (Nat.find_spec hex).2.mono (processGraph_mono G σ htau)
  · exact (hex ⟨edgeCount G, le_rfl, (processGraph_edgeCount G σ).symm ▸ hG⟩).elim

private lemma tendsto_min_atTop {f g : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n ↦ min (f n) (g n)) atTop atTop :=
  tendsto_atTop.mpr fun b ↦
    ((hf.eventually_ge_atTop b).and (hg.eventually_ge_atTop b)).mono fun _ h ↦ le_min h.1 h.2

private lemma whp_of_compl_tendsto_zero {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {E : ∀ n, Set (Ω n)} (hE : ∀ n, MeasurableSet (E n))
    (h0 : Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (nhds 0)) : Whp μ E := by
  rw [whp_def]
  refine (by simpa using tendsto_const_nhds.sub h0 :
    Tendsto (fun n ↦ 1 - (μ n).real (E n)ᶜ) atTop (nhds 1)).congr'
    (Eventually.of_forall fun n ↦ ?_)
  have hadd := measureReal_add_measureReal_compl (μ := μ n) (s := E n) (hE n)
  rw [probReal_univ] at hadd; linarith only [hadd]

private lemma tendsto_zero_of_whp {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {E : ∀ n, Set (Ω n)} (hE : ∀ n, MeasurableSet (E n)) (h : Whp μ E) :
    Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (nhds 0) := by
  rw [whp_def] at h
  refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h :
    Tendsto (fun n ↦ 1 - (μ n).real (E n)) atTop (nhds 0)).congr'
    (Eventually.of_forall fun n ↦ ?_)
  have hadd := measureReal_add_measureReal_compl (μ := μ n) (s := E n) (hE n)
  rw [probReal_univ] at hadd; linarith only [hadd]

private lemma one_add_mul_exp_neg_anti {L x : ℝ} (hL : 0 ≤ L) (hLx : L ≤ x) :
    (1 + x) * Real.exp (-x) ≤ (1 + L) * Real.exp (-L) := by
  have hδ : 0 ≤ x - L := sub_nonneg.mpr hLx
  have h1 : 1 + x ≤ (1 + L) * (1 + (x - L)) := by nlinarith only [hL, hδ]
  have h2 : 1 + (x - L) ≤ Real.exp (x - L) := by linarith only [Real.add_one_le_exp (x - L)]
  have hexp : Real.exp (x - L) * Real.exp (-x) = Real.exp (-L) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (1 + x) * Real.exp (-x) ≤ ((1 + L) * (1 + (x - L))) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
    _ ≤ ((1 + L) * Real.exp (x - L)) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith only [hL]))
        (Real.exp_pos (-x)).le
    _ = (1 + L) * Real.exp (-L) := by rw [mul_assoc, hexp]

private lemma binomial_Iic_one_le_exp_of_mul_ge {d : ℕ} (hd : 1 ≤ d) (p : unitInterval)
    {L : ℝ} (hL : 0 ≤ L) (hLp : L ≤ (d : ℝ) * (p : ℝ)) :
    (Bin(d, p)).real (Set.Iic 1) ≤ Real.exp 1 * (1 + L) * Real.exp (-L) := by
  rw [binomial_real_Iic_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
    Nat.choose_one_right, pow_one, one_mul]
  have hp0 := p.2.1; have hp1 := p.2.2
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
  have hpow_d1 : (1 - (p : ℝ)) ^ (d - 1) ≤ Real.exp 1 * Real.exp (-((d : ℝ) * (p : ℝ))) := by
    calc
      (1 - (p : ℝ)) ^ (d - 1) ≤ (Real.exp (-(p : ℝ))) ^ (d - 1) :=
        pow_le_pow_left₀ hq0 (one_sub_le_exp_neg (p : ℝ)) (d - 1)
      _ = Real.exp (-((d - 1 : ℕ) : ℝ) * (p : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (1 - (d : ℝ) * (p : ℝ)) := Real.exp_le_exp.mpr (by
        rw [Nat.cast_sub hd, Nat.cast_one]; nlinarith only [hp0, hp1])
      _ = Real.exp 1 * Real.exp (-((d : ℝ) * (p : ℝ))) := by rw [← Real.exp_add]; congr 1
  have hpow_d : (1 - (p : ℝ)) ^ d ≤ (1 - (p : ℝ)) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    nlinarith only [pow_nonneg hq0 (d - 1), hp0, hp1]
  have hdp_nn : 0 ≤ (d : ℝ) * (p : ℝ) := by positivity
  calc
    (1 - (p : ℝ)) ^ d + (d : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (d - 1)
        ≤ (1 + (d : ℝ) * (p : ℝ)) * (1 - (p : ℝ)) ^ (d - 1) := by nlinarith only [hpow_d, hdp_nn]
    _ ≤ (1 + (d : ℝ) * (p : ℝ)) * (Real.exp 1 * Real.exp (-((d : ℝ) * (p : ℝ)))) :=
      mul_le_mul_of_nonneg_left hpow_d1 (by linarith only [hdp_nn])
    _ = Real.exp 1 * ((1 + (d : ℝ) * (p : ℝ)) * Real.exp (-((d : ℝ) * (p : ℝ)))) := by ring
    _ ≤ Real.exp 1 * ((1 + L) * Real.exp (-L)) :=
      mul_le_mul_of_nonneg_left (one_add_mul_exp_neg_anti hL hLp) (Real.exp_pos 1).le
    _ = Real.exp 1 * (1 + L) * Real.exp (-L) := by ring

private lemma binomial_Iic_one_ge_of_small {d : ℕ} (hd : 1 ≤ d) (p : unitInterval)
    (hp_half : (p : ℝ) ≤ 1 / 2) (hquad : 2 * (p : ℝ) ^ 2 * (d : ℝ) ≤ 1) :
    ((d : ℝ) * (p : ℝ)) * Real.exp (-1) * Real.exp (-((d : ℝ) * (p : ℝ))) ≤
      (Bin(d, p)).real (Set.Iic 1) := by
  rw [binomial_real_Iic_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
    Nat.choose_one_right, pow_one, one_mul]
  have hp0 := p.2.1; have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hpow_le : (1 - (p : ℝ)) ^ d ≤ (1 - (p : ℝ)) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    nlinarith only [pow_nonneg hq0 (d - 1), hp0, p.2.2]
  have hexp_lb := exp_neg_mul_le_exp_mul_one_sub_pow hp_half d hquad
  have h1mp_lb : Real.exp (-1) * Real.exp (-((d : ℝ) * (p : ℝ))) ≤ (1 - (p : ℝ)) ^ d := by
    have hmul := mul_le_mul_of_nonneg_left hexp_lb (Real.exp_pos (-1)).le
    have hcancel : Real.exp (-1) * (Real.exp 1 * (1 - (p : ℝ)) ^ d) = (1 - (p : ℝ)) ^ d := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have harg : -(p : ℝ) * (d : ℝ) = -((d : ℝ) * (p : ℝ)) := by ring
    rw [harg] at hmul; linarith only [hmul, hcancel]
  have hdp_nn : 0 ≤ (d : ℝ) * (p : ℝ) := by positivity
  calc
    ((d : ℝ) * (p : ℝ)) * Real.exp (-1) * Real.exp (-((d : ℝ) * (p : ℝ)))
        = ((d : ℝ) * (p : ℝ)) * (Real.exp (-1) * Real.exp (-((d : ℝ) * (p : ℝ)))) := by ring
    _ ≤ ((d : ℝ) * (p : ℝ)) * (1 - (p : ℝ)) ^ d := mul_le_mul_of_nonneg_left h1mp_lb hdp_nn
    _ ≤ ((d : ℝ) * (p : ℝ)) * (1 - (p : ℝ)) ^ (d - 1) := mul_le_mul_of_nonneg_left hpow_le hdp_nn
    _ ≤ (1 - (p : ℝ)) ^ d + (d : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (d - 1) := by
      linarith only [pow_nonneg hq0 d]

private lemma log_bounds_of_ge_ten {n : ℕ} (hn : 10 ≤ n) :
    2 ≤ Real.log (n : ℝ) ∧ 0 ≤ Real.log (Real.log (n : ℝ)) ∧
      Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
  have hn_ge : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 2]
    refine Real.log_le_log (Real.exp_pos 2) ?_
    have he1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith only [he1, he2, hn_ge, Real.exp_pos 1]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog2]
  exact ⟨hlog2, Real.log_nonneg (by linarith only [hlog2]),
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith only [hlog2])⟩

private lemma balanced_dirac_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} {n : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hbn : IsBalancedBipartite G A B n)
    (hdn : HasBipartiteDiracMargin G n ε) :
    1 ≤ edgeCount G ∧ 1 ≤ minDeg G ∧ (minDeg G : ℝ) ≤ (n : ℝ) ∧
      (1 / 2 + ε) * (n : ℝ) ≤ (minDeg G : ℝ) ∧ (1 / 2 : ℝ) * (n : ℝ) ≤ (minDeg G : ℝ) ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ (edgeCount G : ℝ) ∧ (edgeCount G : ℝ) ≤ (n : ℝ) ^ 2 := by
  obtain ⟨a₀, _⟩ := Finset.card_pos.mp (by rw [hbn.2.2.1]; omega : 0 < #A)
  let _ : Nonempty V := ⟨a₀⟩
  obtain ⟨v₀, hv₀⟩ := exists_minDeg_vertex G
  have hec := @balanced_bipartite_deg_le_and_edges (fun _ ↦ V) _ _ n G A B ε hbn hdn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg_le : (minDeg G : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr ((minDeg_le_deg G a₀).trans (hec.1 a₀))
  have hdeg_dirac : (1 / 2 + ε) * (n : ℝ) ≤ (minDeg G : ℝ) := by rw [hv₀]; exact hdn v₀
  have hdeg_half : (1 / 2 : ℝ) * (n : ℝ) ≤ (minDeg G : ℝ) := by
    nlinarith only [hdeg_dirac, hε0, hn_pos]
  have hdeg_nat : 1 ≤ minDeg G :=
    Nat.cast_pos.mp (by linarith only [hdeg_half, hn_pos] : (0 : ℝ) < (minDeg G : ℝ))
  have hec_half : (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ (edgeCount G : ℝ) := by
    nlinarith only [hec.2.1, hε0, sq_nonneg (n : ℝ)]
  have hec_nat : 1 ≤ edgeCount G :=
    Nat.cast_pos.mp (by nlinarith only [hec_half, hn_pos] : (0 : ℝ) < (edgeCount G : ℝ))
  exact ⟨hec_nat, hdeg_nat, hdeg_le, hdeg_dirac, hdeg_half, hec_half, hec.2.2⟩

private lemma window_var_bounds {n e d p₀ : ℝ} (hn : 10 ≤ n)
    (he_lb : 1 / 2 * n ^ 2 ≤ e) (he_ub : e ≤ n ^ 2) (hd_le : d ≤ n) (hd_pos : 0 < d)
    (hp_lb : 1 / n ≤ p₀) (hp_ub : p₀ ≤ 6 * (Real.log n / n)) (hp_half : p₀ ≤ 1 / 2)
    (hlog2 : 2 ≤ Real.log n) :
    1 ≤ Real.sqrt (Real.log n) * Real.sqrt (e * p₀ * (1 - p₀)) ∧
      (Real.sqrt (Real.log n) * Real.sqrt (e * p₀ * (1 - p₀)) / e) * d ≤
        6 * (Real.log n * n ^ (-(1 / 2 : ℝ))) := by
  have hn_pos : 0 < n := by linarith only [hn]
  have hp0 : 0 ≤ p₀ := (div_nonneg zero_le_one hn_pos.le).trans hp_lb
  have hvar_lb : 1 ≤ e * p₀ * (1 - p₀) := by
    have he_nn : 0 ≤ e := le_trans (mul_nonneg (by norm_num) (sq_nonneg n)) he_lb
    have h1 := mul_le_mul he_lb hp_lb (div_nonneg zero_le_one hn_pos.le) he_nn
    have h2 := mul_le_mul h1 (by linarith only [hp_half] : (1 / 2 : ℝ) ≤ 1 - p₀)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (mul_nonneg he_nn hp0)
    have hs : 1 / 2 * n ^ 2 * (1 / n) * (1 / 2) = n / 4 := by field_simp [hn_pos.ne']; ring
    linarith only [h2, hs, hn]
  have hc1 : 1 ≤ Real.sqrt (Real.log n) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith only [hlog2]))
  have hσ1 : 1 ≤ Real.sqrt (e * p₀ * (1 - p₀)) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hvar_lb)
  refine ⟨one_le_mul_of_one_le_of_one_le hc1 hσ1, ?_⟩
  have hvar_ub : e * p₀ * (1 - p₀) ≤ 6 * n * Real.log n := by
    have h1 := mul_le_mul he_ub hp_ub hp0 (sq_nonneg n)
    have h2 := mul_le_mul h1 (by linarith only [hp0] : 1 - p₀ ≤ 1)
      (by linarith only [hp_half]) (by positivity)
    have hs : n ^ 2 * (6 * (Real.log n / n)) * 1 = 6 * n * Real.log n := by
      field_simp [hn_pos.ne']
    linarith only [h2, hs]
  have hsqrt6 : Real.sqrt 6 ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcσ_ub : Real.sqrt (Real.log n) * Real.sqrt (e * p₀ * (1 - p₀)) ≤
      3 * Real.sqrt n * Real.log n := by
    have hσ_ub : Real.sqrt (e * p₀ * (1 - p₀)) ≤ 3 * Real.sqrt n * Real.sqrt (Real.log n) := by
      calc
        Real.sqrt (e * p₀ * (1 - p₀)) ≤ Real.sqrt (6 * n * Real.log n) :=
          Real.sqrt_le_sqrt hvar_ub
        _ = Real.sqrt 6 * (Real.sqrt n * Real.sqrt (Real.log n)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]; ring
        _ ≤ 3 * (Real.sqrt n * Real.sqrt (Real.log n)) :=
          mul_le_mul_of_nonneg_right hsqrt6 (by positivity)
        _ = 3 * Real.sqrt n * Real.sqrt (Real.log n) := by ring
    calc
      Real.sqrt (Real.log n) * Real.sqrt (e * p₀ * (1 - p₀))
          ≤ Real.sqrt (Real.log n) * (3 * Real.sqrt n * Real.sqrt (Real.log n)) :=
            mul_le_mul_of_nonneg_left hσ_ub (by positivity)
      _ = 3 * Real.sqrt n * (Real.sqrt (Real.log n)) ^ 2 := by ring
      _ = 3 * Real.sqrt n * Real.log n := by rw [Real.sq_sqrt (by linarith only [hlog2])]
  have hdiv : Real.sqrt (Real.log n) * Real.sqrt (e * p₀ * (1 - p₀)) / e ≤
      (3 * Real.sqrt n * Real.log n) / (1 / 2 * n ^ 2) :=
    div_le_div₀ (by positivity) hcσ_ub (by positivity) he_lb
  have hmul := mul_le_mul hdiv hd_le hd_pos.le (by positivity)
  have hrpow : Real.sqrt n * n / n ^ 2 = n ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast n 2, Nat.cast_ofNat]
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
    congr 1; ring
  have hid : ((3 * Real.sqrt n * Real.log n) / (1 / 2 * n ^ 2)) * n =
      6 * (Real.log n * n ^ (-(1 / 2 : ℝ))) := by
    calc
      ((3 * Real.sqrt n * Real.log n) / (1 / 2 * n ^ 2)) * n
          = 6 * (Real.log n * (Real.sqrt n * n / n ^ 2)) := by ring
      _ = 6 * (Real.log n * n ^ (-(1 / 2 : ℝ))) := by rw [hrpow]
  linarith only [hmul, hid]

/-- Any `ε : ℝ` witnessing `HasBipartiteDiracMargin (G n) n ε` on a balanced bipartite graph
sequence automatically satisfies `ε ≤ 1 / 2`. -/
theorem eps_le_half_of_eventually_balanced_dirac
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {G : ∀ n, SimpleGraph (V n)} {A B : ∀ n, Finset (V n)} {ε : ℝ}
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    ε ≤ 1 / 2 := by
  obtain ⟨n, hbn, hdn, hn1⟩ := (hbal.and (hdirac.and (eventually_ge_atTop 1))).exists
  obtain ⟨a, _⟩ := Finset.card_pos.mp (by rw [hbn.2.2.1]; omega : 0 < #(A n))
  have hdeg_le : (deg (G n) a : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr ((balanced_bipartite_deg_le_and_edges hbn hdn).1 a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle1 : 1 / 2 + ε ≤ 1 :=
    le_of_mul_le_mul_right (by linarith only [hdeg_le, hdn a] : (1 / 2 + ε) * (n : ℝ) ≤ 1 * n)
      hn_pos
  linarith only [hle1]

end ThresholdHelpers

/-! ### 4. Sharp Threshold for Hamiltonicity (Corollary 1.3) -/

section SharpThreshold

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinThreshold {W : Type*} [Fintype W]
    (G : SimpleGraph W) : MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-- Upper-threshold part of Corollary 1.3 (`cor:threshold`) conditional on `τ_2 = τ_ℋ` whp. -/
private lemma sharp_threshold_hamiltonian_of_hitting_time
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε) (p : ℕ → unitInterval) (γ : ℕ → ℝ)
    (hγ : Tendsto γ atTop atTop)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε)
    (hp : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) + γ n) /
        (minDeg (G n) : ℝ) ≤ (p n : ℝ))
    (hht : Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ = tauHam (G n) σ})) :
    Whp (fun n ↦ subgraphBinomial (G n) (p n))
      (fun n ↦ {H : SimpleGraph (V n) | H.IsHamiltonian}) := by
  let γ₀ : ℕ → ℝ := fun n ↦ min (γ n) (Real.log (n : ℝ))
  let q₀ : ℕ → ℝ := fun n ↦
    (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) + γ₀ n) / (minDeg (G n) : ℝ)
  let p₀ : ℕ → unitInterval := fun n ↦
    ⟨max 0 (min 1 (q₀ n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let c : ℕ → ℝ := fun n ↦ Real.sqrt (Real.log (n : ℝ))
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hγ₀_top : Tendsto γ₀ atTop atTop := tendsto_min_atTop hγ hlog_top
  have hc_top : Tendsto c atTop atTop := Real.tendsto_sqrt_atTop.comp hlog_top
  have h6log_small : ∀ᶠ n : ℕ in atTop, 6 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 :=
    ((tendsto_log_div_self_zero.const_mul (6 : ℝ)).eventually
      (gt_mem_nhds (by norm_num : (6 : ℝ) * 0 < 1 / 2))).mono fun _ h ↦ h.le
  have hrpow_small : ∀ᶠ n : ℕ in atTop,
      6 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 / 2 :=
    (((tendsto_log_mul_rpow_neg_zero (c := 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (6 : ℝ)).eventually (gt_mem_nhds (by norm_num : (6 : ℝ) * 0 < 1 / 2))).mono
      fun _ h ↦ h.le
  have h2εn : ∀ᶠ n : ℕ in atTop, 1 / (2 * ε) ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (2 * ε))
  have hbase : ∀ᶠ n in atTop,
      (p₀ n : ℝ) = q₀ n ∧ (p₀ n : ℝ) ≤ (p n : ℝ) ∧ 1 ≤ edgeCount (G n) ∧ 1 ≤ minDeg (G n) ∧
      (G n).IsHamiltonian ∧
      1 ≤ c n * Real.sqrt ((edgeCount (G n) : ℝ) * (p₀ n : ℝ) * (1 - (p₀ n : ℝ))) ∧
      (c n * Real.sqrt ((edgeCount (G n) : ℝ) * (p₀ n : ℝ) * (1 - (p₀ n : ℝ))) /
        (edgeCount (G n) : ℝ)) * (minDeg (G n) : ℝ) ≤ γ₀ n / 2 := by
    filter_upwards [hbal, hdirac, hp, eventually_ge_atTop 10, hγ₀_top.eventually_ge_atTop 1,
      h6log_small, hrpow_small, h2εn] with n hbn hdn hpn hn10 hγ₀1 h6l hrp hεn
    obtain ⟨hlog2, hll_nn, hll_le⟩ := log_bounds_of_ge_ten hn10
    obtain ⟨hec_nat, hdeg_nat, hdeg_le, hdeg_dirac, hdeg_half, hec_half, hec_ub⟩ :=
      balanced_dirac_bounds (by omega) hε0 hbn hdn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdeg_pos : (0 : ℝ) < (minDeg (G n) : ℝ) := Nat.cast_pos.mpr hdeg_nat
    have hham : (G n).IsHamiltonian := by
      refine moon_moser_isHamiltonian_real hbn (by omega) ?_
      have h1 : 1 ≤ 2 * ε * (n : ℝ) := by
        have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hεn
        linarith only [h]
      linarith only [hdeg_dirac, h1]
    have hnum_ge : Real.log (n : ℝ) ≤ Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) + γ₀ n := by
      linarith only [hll_nn, hγ₀1]
    have hnum_le :
        Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) + γ₀ n ≤ 3 * Real.log (n : ℝ) := by
      linarith only [hll_le, min_le_right (γ n) (Real.log (n : ℝ))]
    have hq₀_lb : Real.log (n : ℝ) / (n : ℝ) ≤ q₀ n :=
      (div_le_div_of_nonneg_left (by linarith only [hlog2]) hdeg_pos hdeg_le).trans
        (div_le_div_of_nonneg_right hnum_ge hdeg_pos.le)
    have hq₀_ub : q₀ n ≤ 6 * (Real.log (n : ℝ) / (n : ℝ)) := by
      calc
        q₀ n ≤ (3 * Real.log (n : ℝ)) / ((1 / 2 : ℝ) * (n : ℝ)) :=
          div_le_div₀ (by linarith only [hlog2]) hnum_le (by positivity) hdeg_half
        _ = 6 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    have hq₀_half : q₀ n ≤ 1 / 2 := hq₀_ub.trans h6l
    have hq₀_nn : 0 ≤ q₀ n := (div_nonneg (by linarith only [hlog2]) hn_pos.le).trans hq₀_lb
    have hp₀_eq : (p₀ n : ℝ) = q₀ n := by
      dsimp only [p₀]
      rw [min_eq_right (by linarith only [hq₀_half]), max_eq_right hq₀_nn]
    have hp₀_le_p : (p₀ n : ℝ) ≤ (p n : ℝ) := hp₀_eq ▸
      (div_le_div_of_nonneg_right (by linarith only [min_le_left (γ n) (Real.log (n : ℝ))])
        hdeg_pos.le).trans hpn
    have hp₀_inv : 1 / (n : ℝ) ≤ (p₀ n : ℝ) := hp₀_eq ▸
      (div_le_div_of_nonneg_right (by linarith only [hlog2]) hn_pos.le).trans hq₀_lb
    obtain ⟨hcσ_ge1, hcσ_ub⟩ := window_var_bounds (by exact_mod_cast hn10) hec_half hec_ub
      hdeg_le hdeg_pos hp₀_inv (hp₀_eq ▸ hq₀_ub) (hp₀_eq ▸ hq₀_half) hlog2
    exact ⟨hp₀_eq, hp₀_le_p, hec_nat, hdeg_nat, hham, hcσ_ge1, by linarith only [hcσ_ub, hrp, hγ₀1]⟩
  have hp₀_whp : Whp (fun n ↦ subgraphBinomial (G n) (p₀ n))
      (fun n ↦ {H : SimpleGraph (V n) | H.IsHamiltonian}) := by
    refine whp_binomial_of_whp_uniform_window G p₀ (fun _ H ↦ H.IsHamiltonian) c hc_top ?_
    intro m hm_win
    let p' : ℕ → unitInterval := fun n ↦
      ⟨min ((m n : ℝ) / (edgeCount (G n) : ℝ)) 1,
        Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
    have hGp'_min2 : Whp (fun n ↦ subgraphBinomial (G n) (p' n))
        (fun n ↦ {H : SimpleGraph (V n) | 2 ≤ minDeg H}) := by
      have _ := fun n ↦ isProbabilityMeasure_subgraphBinomial (G n) (p' n)
      refine whp_of_compl_tendsto_zero (fun _ ↦ (Set.toFinite _).measurableSet) ?_
      have hexp_zero : Tendsto (fun n ↦ 8 * Real.exp 1 * Real.exp (-(γ₀ n / 2)))
          atTop (nhds 0) := by
        have hbot : Tendsto (fun n ↦ -(γ₀ n / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hγ₀_top.atTop_div_const (by norm_num : (0 : ℝ) < 2))
        simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (8 * Real.exp 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hbal, hbase, hm_win, eventually_ge_atTop 10,
        hγ₀_top.eventually_ge_atTop 1] with n hbn hb ⟨hm_le, hm_abs⟩ hn10 hγ₀1
      obtain ⟨hp₀_eq, _, hec_pos_nat, hdeg_pos_nat, _, _, hwin_shift⟩ := hb
      obtain ⟨hlog2, hll_nn, hll_le⟩ := log_bounds_of_ge_ten hn10
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog2]
      have hec_pos : (0 : ℝ) < (edgeCount (G n) : ℝ) := Nat.cast_pos.mpr hec_pos_nat
      have hdeg_pos : (0 : ℝ) < (minDeg (G n) : ℝ) := Nat.cast_pos.mpr hdeg_pos_nat
      have hp'_eq : (p' n : ℝ) = (m n : ℝ) / (edgeCount (G n) : ℝ) :=
        min_eq_left ((div_le_one hec_pos).mpr (Nat.cast_le.mpr hm_le))
      have hp'_lb : (p₀ n : ℝ) -
          c n * Real.sqrt ((edgeCount (G n) : ℝ) * (p₀ n : ℝ) * (1 - (p₀ n : ℝ))) /
            (edgeCount (G n) : ℝ) ≤ (p' n : ℝ) := by
        have hm_lb : (edgeCount (G n) : ℝ) * (p₀ n : ℝ) -
            c n * Real.sqrt ((edgeCount (G n) : ℝ) * (p₀ n : ℝ) * (1 - (p₀ n : ℝ))) ≤
              (m n : ℝ) := by
          linarith only [(abs_le.mp hm_abs).1]
        have h1 := div_le_div_of_nonneg_right hm_lb hec_pos.le
        rw [sub_div, mul_div_cancel_left₀ _ hec_pos.ne'] at h1
        exact hp'_eq ▸ h1
      let L : ℝ := Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) + γ₀ n / 2
      have hLp' : L ≤ (minDeg (G n) : ℝ) * (p' n : ℝ) := by
        have hdp₀ : (minDeg (G n) : ℝ) * (p₀ n : ℝ) =
            Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) + γ₀ n := by
          rw [hp₀_eq]; exact mul_div_cancel₀ _ hdeg_pos.ne'
        have hmul := mul_le_mul_of_nonneg_left hp'_lb hdeg_pos.le
        have hsub : (minDeg (G n) : ℝ) * ((p₀ n : ℝ) -
            c n * Real.sqrt ((edgeCount (G n) : ℝ) * (p₀ n : ℝ) * (1 - (p₀ n : ℝ))) /
              (edgeCount (G n) : ℝ)) = (minDeg (G n) : ℝ) * (p₀ n : ℝ) -
            (c n * Real.sqrt ((edgeCount (G n) : ℝ) * (p₀ n : ℝ) * (1 - (p₀ n : ℝ))) /
              (edgeCount (G n) : ℝ)) * (minDeg (G n) : ℝ) := by ring
        dsimp only [L]; linarith only [hmul, hsub, hdp₀, hwin_shift]
      let _ : Nonempty (V n) :=
        ⟨(Finset.card_pos.mp (by rw [hbn.2.2.1]; omega : 0 < #(A n))).choose⟩
      have hsub_union : {H : SimpleGraph (V n) | 2 ≤ minDeg H}ᶜ ⊆
          ⋃ v : V n, {H : SimpleGraph (V n) | deg H v ≤ 1} := fun H hH ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hH
        obtain ⟨v, hv⟩ := exists_minDeg_vertex H
        exact Set.mem_iUnion.mpr ⟨v, show deg H v ≤ 1 by omega⟩
      have hunion_bound : (subgraphBinomial (G n) (p' n)).real
          {H : SimpleGraph (V n) | 2 ≤ minDeg H}ᶜ ≤
          (2 * (n : ℝ)) * (Bin(minDeg (G n), p' n)).real (Set.Iic 1) :=
        calc
          _ ≤ (subgraphBinomial (G n) (p' n)).real
                (⋃ v : V n, {H : SimpleGraph (V n) | deg H v ≤ 1}) :=
              measureReal_mono hsub_union (measure_ne_top _ _)
          _ ≤ ∑ v : V n, (subgraphBinomial (G n) (p' n)).real {H | deg H v ≤ 1} :=
              measureReal_iUnion_fintype_le _
          _ = ∑ v : V n, (Bin(deg (G n) v, p' n)).real (Set.Iic 1) :=
              Finset.sum_congr rfl fun v _ ↦ subgraphBinomial_deg_le_real_eq (G n) (p' n) v 1
          _ ≤ ∑ _v : V n, (Bin(minDeg (G n), p' n)).real (Set.Iic 1) :=
              Finset.sum_le_sum fun v _ ↦
                binomial_real_Iic_one_anti (p' n) (minDeg_le_deg (G n) v)
          _ = (2 * (n : ℝ)) * (Bin(minDeg (G n), p' n)).real (Set.Iic 1) := by
              rw [Finset.sum_const, Finset.card_univ, hbn.card_eq, nsmul_eq_mul,
                Nat.cast_mul, Nat.cast_ofNat]
      have hbin_le := binomial_Iic_one_le_exp_of_mul_ge hdeg_pos_nat (p' n)
        (by dsimp only [L]; linarith only [hlog2, hll_nn, hγ₀1]) hLp'
      have hexp_L : Real.exp (-L) =
          (n : ℝ)⁻¹ * (Real.log (n : ℝ))⁻¹ * Real.exp (-(γ₀ n / 2)) := by
        have hs : -L = -Real.log (n : ℝ) + -Real.log (Real.log (n : ℝ)) + -(γ₀ n / 2) := by
          dsimp only [L]; ring
        rw [hs, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos,
          Real.exp_neg, Real.exp_log hlog_pos]
      have hdiv4 : (1 + L) / Real.log (n : ℝ) ≤ 4 := (div_le_iff₀ hlog_pos).mpr
        (by dsimp only [L]; linarith only [hlog2, hll_le, min_le_right (γ n) (Real.log (n : ℝ))])
      calc
        _ ≤ (2 * (n : ℝ)) * (Real.exp 1 * (1 + L) * Real.exp (-L)) :=
            hunion_bound.trans (mul_le_mul_of_nonneg_left hbin_le (by positivity))
        _ = 2 * Real.exp 1 * ((n : ℝ) * (n : ℝ)⁻¹) *
              ((1 + L) * (Real.log (n : ℝ))⁻¹) * Real.exp (-(γ₀ n / 2)) := by rw [hexp_L]; ring
        _ = (2 * Real.exp 1 * Real.exp (-(γ₀ n / 2))) * ((1 + L) / Real.log (n : ℝ)) := by
            rw [mul_inv_cancel₀ hn_pos.ne', mul_one, ← div_eq_mul_inv]; ring
        _ ≤ (2 * Real.exp 1 * Real.exp (-(γ₀ n / 2))) * 4 :=
            mul_le_mul_of_nonneg_left hdiv4 (by positivity)
        _ = 8 * Real.exp 1 * Real.exp (-(γ₀ n / 2)) := by ring
    have hGm_min2 : Whp (fun n ↦ subgraphUniform (G n) (m n))
        (fun n ↦ {H : SimpleGraph (V n) | 2 ≤ minDeg H}) :=
      whp_uniform_of_whp_binomial G (fun _ H ↦ 2 ≤ minDeg H)
        (fun _ _ _ h12 hmin1 ↦ hmin1.trans (minDeg_mono h12)) m
        (hbase.mono fun _ h ↦ h.2.2.1) (hm_win.mono fun _ h ↦ h.1) hGp'_min2
    have hproc_tau2 : Whp (fun n ↦ edgeOrderMeasure (G n))
        (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ ≤ m n}) := by
      have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hGm_min2 tendsto_const_nhds ?_
        (Eventually.of_forall fun _ ↦
          (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
      filter_upwards [hm_win] with n ⟨hm_le, _⟩
      have : Countable (V n) := inferInstance
      rw [← map_edgeOrderMeasure_processGraph (G n) hm_le, measureReal_def,
        Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
        ← measureReal_def]
      exact measureReal_mono (fun σ hmin ↦ tauTwo_le_of_minDeg_le (G n) σ hm_le hmin)
        (measure_ne_top _ _)
    have hproc_ham : Whp (fun n ↦ edgeOrderMeasure (G n))
        (fun n ↦
          {σ : Equiv.Perm (edgeFin (G n)) | (processGraph (G n) σ (m n)).IsHamiltonian}) := by
      have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
      refine whp_of_compl_tendsto_zero (fun _ ↦ (Set.toFinite _).measurableSet) ?_
      have hsum0 : Tendsto (fun n ↦ (edgeOrderMeasure (G n)).real {σ | tauTwo (G n) σ ≤ m n}ᶜ +
          (edgeOrderMeasure (G n)).real {σ | tauTwo (G n) σ = tauHam (G n) σ}ᶜ) atTop (nhds 0) := by
        simpa using (tendsto_zero_of_whp (fun _ ↦ (Set.toFinite _).measurableSet) hproc_tau2).add
          (tendsto_zero_of_whp (fun _ ↦ (Set.toFinite _).measurableSet) hht)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      filter_upwards [hbase] with n hb
      refine (measureReal_mono (fun σ hnot ↦ ?_) (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
      by_cases h1 : tauTwo (G n) σ ≤ m n
      · by_cases h2 : tauTwo (G n) σ = tauHam (G n) σ
        · exact absurd (isHamiltonian_of_tauHam_le hb.2.2.2.2.1 σ (h2 ▸ h1)) hnot
        · exact Or.inr h2
      · exact Or.inl h1
    refine hproc_ham.congr' ?_
    filter_upwards [hm_win] with n ⟨hm_le, _⟩
    have : Countable (V n) := inferInstance
    rw [← map_edgeOrderMeasure_processGraph (G n) hm_le]
    conv_rhs =>
      rw [measureReal_def,
        Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet,
        ← measureReal_def]
    rfl
  have _ := fun n ↦ isProbabilityMeasure_subgraphBinomial (G n) (p n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp₀_whp tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hbase] with n hb
  exact subgraphBinomial_mono_of_monotone (G n) hb.2.1 (fun _ _ hle hH ↦ hH.mono hle)

/-- **Corollary 1.3 (upper threshold)**:
Let `ε > 0` and let `G_n` be a balanced bipartite graph sequence on `2n` vertices with
`δ(G_n) ≥ (1/2 + ε) n`. If `p_n ≥ (log n + log log n + ω(1)) / δ(G_n)`, then `(G_n)_{p_n}` is
Hamiltonian with high probability. -/
theorem sharp_threshold_hamiltonian
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε) (p : ℕ → unitInterval) (γ : ℕ → ℝ)
    (hγ : Tendsto γ atTop atTop)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε)
    (hp : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) + γ n) /
        (minDeg (G n) : ℝ) ≤ (p n : ℝ)) :
    Whp (fun n ↦ subgraphBinomial (G n) (p n))
      (fun n ↦ {H : SimpleGraph (V n) | H.IsHamiltonian}) :=
  sharp_threshold_hamiltonian_of_hitting_time G A B hε0 p γ hγ hbal hdirac hp
    (main_hitting_time_eq G A B hε0 hbal hdirac)

private lemma prob_hamiltonian_le_of_side_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hn : 2 ≤ n)
    {S : Finset V} (hSA : S ⊆ A) (hdeg : ∀ v ∈ S, deg G v = minDeg G) (p : unitInterval) :
    (subgraphBinomial G p).real {H : SimpleGraph V | H.IsHamiltonian} ≤
      Real.exp (-((#S : ℝ) * (Bin(minDeg G, p)).real (Set.Iic 1))) := by
  have _ := isProbabilityMeasure_subgraphBinomial G p
  have hcard3 : 3 ≤ Fintype.card V := by rw [hbal.card_eq]; omega
  let q : ℝ := (Bin(minDeg G, p)).real (Set.Iic 1)
  have hq_le1 : q ≤ 1 := by
    have _ : IsProbabilityMeasure (Bin(minDeg G, p)) := inferInstance
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  calc
    (subgraphBinomial G p).real {H : SimpleGraph V | H.IsHamiltonian}
        ≤ (subgraphBinomial G p).real {H : SimpleGraph V | ∀ v ∈ S, 2 ≤ deg H v} :=
          measureReal_mono (fun _ hH v _ ↦ (two_le_minDeg_of_isHamiltonian hcard3 hH).trans
            (minDeg_le_deg _ v)) (measure_ne_top _ _)
    _ = ∏ v ∈ S, (1 - (Bin(deg G v, p)).real (Set.Iic 1)) :=
          subgraphBinomial_subset_deg_ge_two_real_eq_prod hbal hSA p
    _ = (1 - q) ^ #S := by
          rw [Finset.prod_congr rfl (fun v hv ↦ by rw [hdeg v hv]), Finset.prod_const]
    _ ≤ (Real.exp (-q)) ^ #S :=
          pow_le_pow_left₀ (by linarith only [hq_le1]) (one_sub_le_exp_neg q) #S
    _ = Real.exp (-((#S : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Corollary 1.3 (`cor:threshold`, lower threshold)**:
If `p ≤ (log n + log log n - ω(1)) / δ(G)` and `G` has at least `β n` vertices of degree `δ(G)`
for some `β > 0`, then `G_p` is non-Hamiltonian whp. -/
theorem sharp_threshold_not_hamiltonian
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε β : ℝ} (hε0 : 0 < ε) (hβ0 : 0 < β) (p : ℕ → unitInterval) (γ : ℕ → ℝ)
    (hγ : Tendsto γ atTop atTop)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε)
    (hp : ∀ᶠ n : ℕ in atTop,
      (p n : ℝ) ≤ (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - γ n) /
        (minDeg (G n) : ℝ))
    (hmany : ∀ᶠ n : ℕ in atTop,
      β * (n : ℝ) ≤ (#((Finset.univ : Finset (V n)).filter fun v ↦
        deg (G n) v = minDeg (G n)) : ℝ)) :
    Whp (fun n ↦ subgraphBinomial (G n) (p n))
      (fun n ↦ {H : SimpleGraph (V n) | ¬ H.IsHamiltonian}) := by
  let γ₀ : ℕ → ℝ := fun n ↦ min (γ n) ((1 / 2 : ℝ) * Real.log (n : ℝ))
  let q₀ : ℕ → ℝ := fun n ↦
    (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - γ₀ n) / (minDeg (G n) : ℝ)
  let p₀ : ℕ → unitInterval := fun n ↦
    ⟨max 0 (min 1 (q₀ n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hγ₀_top : Tendsto γ₀ atTop atTop :=
    tendsto_min_atTop hγ (hlog_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have h4log_small : ∀ᶠ n : ℕ in atTop, 4 * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 :=
    ((tendsto_log_div_self_zero.const_mul (4 : ℝ)).eventually
      (gt_mem_nhds (by norm_num : (4 : ℝ) * 0 < 1 / 2))).mono fun _ h ↦ h.le
  have hquad_small : ∀ᶠ n : ℕ in atTop,
      32 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ)) ≤ 1 :=
    (((tendsto_log_pow_mul_rpow_neg_zero 2 zero_lt_one).const_mul (32 : ℝ)).eventually
      (gt_mem_nhds (by norm_num : (32 : ℝ) * 0 < 1))).mono fun _ h ↦ h.le
  have _ := fun n ↦ isProbabilityMeasure_subgraphBinomial (G n) (p n)
  refine whp_of_compl_tendsto_zero (fun _ ↦ (Set.toFinite _).measurableSet) ?_
  have hexp_zero : Tendsto
      (fun n ↦ Real.exp (-((β / 4) * Real.exp (-1) * Real.exp (γ₀ n)))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((Real.tendsto_exp_atTop.comp hγ₀_top).const_mul_atTop (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hbal, hdirac, hp, hmany, eventually_ge_atTop 10,
    hγ₀_top.eventually_ge_atTop 1, h4log_small, hquad_small] with
    n hbn hdn hpn hmany_n hn10 hγ₀1 h4l hquad_n
  obtain ⟨hlog2, hll_nn, hll_le⟩ := log_bounds_of_ge_ten hn10
  obtain ⟨_, hdeg_nat, hdeg_le, _, hdeg_half, _, _⟩ :=
    balanced_dirac_bounds (by omega) hε0 hbn hdn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog2]
  have hdeg_pos : (0 : ℝ) < (minDeg (G n) : ℝ) := Nat.cast_pos.mpr hdeg_nat
  have hnum_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - γ₀ n := by
    linarith only [hll_nn, min_le_right (γ n) ((1 / 2 : ℝ) * Real.log (n : ℝ))]
  have hnum_le : Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - γ₀ n ≤ 2 * Real.log (n : ℝ) := by
    linarith only [hll_le, hγ₀1]
  have hq₀_lb : (1 / 2 : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ q₀ n :=
    (div_le_div_of_nonneg_left (by positivity) hdeg_pos hdeg_le).trans
      (div_le_div_of_nonneg_right hnum_ge hdeg_pos.le)
  have hq₀_ub : q₀ n ≤ 4 * (Real.log (n : ℝ) / (n : ℝ)) := by
    calc
      q₀ n ≤ (2 * Real.log (n : ℝ)) / ((1 / 2 : ℝ) * (n : ℝ)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hdeg_half
      _ = 4 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  have hq₀_half : q₀ n ≤ 1 / 2 := hq₀_ub.trans h4l
  have hq₀_nn : 0 ≤ q₀ n :=
    (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) / (n : ℝ)).trans hq₀_lb
  have hp₀_eq : (p₀ n : ℝ) = q₀ n := by
    dsimp only [p₀]
    rw [min_eq_right (by linarith only [hq₀_half]), max_eq_right hq₀_nn]
  have hp_le_p₀ : (p n : ℝ) ≤ (p₀ n : ℝ) := by
    have hγ_le : γ₀ n ≤ γ n := min_le_left _ _
    rw [hp₀_eq]
    exact hpn.trans (div_le_div_of_nonneg_right (by linarith only [hγ_le]) hdeg_pos.le)
  have hcompl_eq : {H : SimpleGraph (V n) | ¬ H.IsHamiltonian}ᶜ =
      {H : SimpleGraph (V n) | H.IsHamiltonian} := by ext H; simp
  rw [hcompl_eq]
  have hmono_p := subgraphBinomial_mono_of_monotone (G n) hp_le_p₀
    (Q := fun H : SimpleGraph (V n) ↦ H.IsHamiltonian) (fun _ _ hle hH ↦ hH.mono hle)
  let S₀ : Finset (V n) :=
    (Finset.univ : Finset (V n)).filter fun v ↦ deg (G n) v = minDeg (G n)
  let q : ℝ := (Bin(minDeg (G n), p₀ n)).real (Set.Iic 1)
  have hq_nn : 0 ≤ q := measureReal_nonneg
  have hq_lb : (1 / 2 : ℝ) * Real.exp (-1) * (n : ℝ)⁻¹ * Real.exp (γ₀ n) ≤ q := by
    have hquad_p₀ : 2 * (p₀ n : ℝ) ^ 2 * (minDeg (G n) : ℝ) ≤ 1 := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (p₀ n).2.1 (hp₀_eq ▸ hq₀_ub) 2) (by norm_num : (0 : ℝ) ≤ 2))
        hdeg_le hdeg_pos.le (by positivity)
      have hid : 2 * (4 * (Real.log (n : ℝ) / (n : ℝ))) ^ 2 * (n : ℝ) =
          32 * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one]; field_simp [hn_pos.ne']; ring
      linarith only [h1, hid, hquad_n]
    have hdp₀_eq : (minDeg (G n) : ℝ) * (p₀ n : ℝ) =
        Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - γ₀ n := by
      rw [hp₀_eq]; exact mul_div_cancel₀ _ hdeg_pos.ne'
    have hexp_dp₀ : Real.exp (-((minDeg (G n) : ℝ) * (p₀ n : ℝ))) =
        (n : ℝ)⁻¹ * (Real.log (n : ℝ))⁻¹ * Real.exp (γ₀ n) := by
      have hs : -((minDeg (G n) : ℝ) * (p₀ n : ℝ)) =
          -Real.log (n : ℝ) + -Real.log (Real.log (n : ℝ)) + γ₀ n := by rw [hdp₀_eq]; ring
      rw [hs, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hn_pos,
        Real.exp_neg, Real.exp_log hlog_pos]
    calc
      (1 / 2 : ℝ) * Real.exp (-1) * (n : ℝ)⁻¹ * Real.exp (γ₀ n)
          = ((1 / 2 : ℝ) * Real.log (n : ℝ)) * Real.exp (-1) *
              ((n : ℝ)⁻¹ * (Real.log (n : ℝ))⁻¹ * Real.exp (γ₀ n)) := by
            have hlinv : Real.log (n : ℝ) * (Real.log (n : ℝ))⁻¹ = 1 :=
              mul_inv_cancel₀ hlog_pos.ne'
            calc
              (1 / 2 : ℝ) * Real.exp (-1) * (n : ℝ)⁻¹ * Real.exp (γ₀ n)
                  = (1 / 2 : ℝ) * (Real.log (n : ℝ) * (Real.log (n : ℝ))⁻¹) *
                      Real.exp (-1) * (n : ℝ)⁻¹ * Real.exp (γ₀ n) := by rw [hlinv, mul_one]
              _ = ((1 / 2 : ℝ) * Real.log (n : ℝ)) * Real.exp (-1) *
                    ((n : ℝ)⁻¹ * (Real.log (n : ℝ))⁻¹ * Real.exp (γ₀ n)) := by ring
      _ ≤ ((minDeg (G n) : ℝ) * (p₀ n : ℝ)) * Real.exp (-1) *
            Real.exp (-((minDeg (G n) : ℝ) * (p₀ n : ℝ))) := by
          rw [← hexp_dp₀]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith only [hdp₀_eq, hnum_ge]) (Real.exp_pos (-1)).le) (Real.exp_pos _).le
      _ ≤ q := binomial_Iic_one_ge_of_small hdeg_nat (p₀ n) (hp₀_eq ▸ hq₀_half) hquad_p₀
  have hnq_lb : (β / 4) * Real.exp (-1) * Real.exp (γ₀ n) ≤ (β / 2) * (n : ℝ) * q := by
    have hmul := mul_le_mul_of_nonneg_left hq_lb (by positivity : 0 ≤ (β / 2) * (n : ℝ))
    have hid : (β / 2) * (n : ℝ) * ((1 / 2 : ℝ) * Real.exp (-1) * (n : ℝ)⁻¹ * Real.exp (γ₀ n)) =
        (β / 4) * Real.exp (-1) * Real.exp (γ₀ n) := by
      have : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn_pos.ne'
      calc
        _ = (β / 4) * ((n : ℝ) * (n : ℝ)⁻¹) * Real.exp (-1) * Real.exp (γ₀ n) := by ring
        _ = (β / 4) * Real.exp (-1) * Real.exp (γ₀ n) := by rw [this, mul_one]
    linarith only [hmul, hid]
  have hside_cases : (β / 2) * (n : ℝ) ≤ (#(S₀ ∩ A n) : ℝ) ∨
      (β / 2) * (n : ℝ) ≤ (#(S₀ ∩ B n) : ℝ) := by
    have hsub : S₀ ⊆ (S₀ ∩ A n) ∪ (S₀ ∩ B n) := fun v hv ↦ by
      rcases Finset.mem_union.mp (hbn.2.1 ▸ Finset.mem_univ v) with hvA | hvB
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvB⟩)
    have hsplit_r : (#S₀ : ℝ) ≤ (#(S₀ ∩ A n) : ℝ) + (#(S₀ ∩ B n) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    by_contra hnot
    push Not at hnot
    linarith only [hmany_n, hsplit_r, hnot.1, hnot.2]
  have hp₀_ub : (subgraphBinomial (G n) (p₀ n)).real {H : SimpleGraph (V n) | H.IsHamiltonian} ≤
      Real.exp (-((β / 4) * Real.exp (-1) * Real.exp (γ₀ n))) := by
    rcases hside_cases with hA | hB
    · refine (prob_hamiltonian_le_of_side_subset hbn (by omega) (S := S₀ ∩ A n)
        Finset.inter_subset_right (fun v hv ↦ (Finset.mem_filter.mp
          (Finset.mem_inter.mp hv).1).2) (p₀ n)).trans (Real.exp_le_exp.mpr ?_)
      have h2 := mul_le_mul_of_nonneg_right hA hq_nn
      dsimp only [q] at hnq_lb h2; linarith only [hnq_lb, h2]
    · refine (prob_hamiltonian_le_of_side_subset hbn.symm (by omega) (S := S₀ ∩ B n)
        Finset.inter_subset_right (fun v hv ↦ (Finset.mem_filter.mp
          (Finset.mem_inter.mp hv).1).2) (p₀ n)).trans (Real.exp_le_exp.mpr ?_)
      have h2 := mul_le_mul_of_nonneg_right hB hq_nn
      dsimp only [q] at hnq_lb h2; linarith only [hnq_lb, h2]
  exact hmono_p.trans hp₀_ub

/-- **Corollary 1.3**:
For a balanced bipartite graph `G_n` on `2n` vertices with `δ(G_n) ≥ (1/2 + ε) n` (`ε > 0`),
`(log n + log log n) / δ(G_n)` is a sharp threshold for Hamiltonicity of `(G_n)_p`. -/
theorem sharp_threshold
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    (∀ (p : ℕ → unitInterval) (γ : ℕ → ℝ),
      Tendsto γ atTop atTop →
      (∀ᶠ n : ℕ in atTop,
        (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) + γ n) /
          (minDeg (G n) : ℝ) ≤ (p n : ℝ)) →
      Whp (fun n ↦ subgraphBinomial (G n) (p n))
        (fun n ↦ {H : SimpleGraph (V n) | H.IsHamiltonian})) ∧
    (∀ (p : ℕ → unitInterval) (γ : ℕ → ℝ) {β : ℝ},
      0 < β →
      Tendsto γ atTop atTop →
      (∀ᶠ n : ℕ in atTop,
        (p n : ℝ) ≤ (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - γ n) /
          (minDeg (G n) : ℝ)) →
      (∀ᶠ n : ℕ in atTop,
        β * (n : ℝ) ≤ (#((Finset.univ : Finset (V n)).filter fun v ↦
          deg (G n) v = minDeg (G n)) : ℝ)) →
      Whp (fun n ↦ subgraphBinomial (G n) (p n))
        (fun n ↦ {H : SimpleGraph (V n) | ¬ H.IsHamiltonian})) :=
  ⟨fun p γ hγ hp ↦
    sharp_threshold_hamiltonian G A B hε0 p γ hγ hbal hdirac hp,
   fun p γ {_} hβ0 hγ hp hmany ↦
    sharp_threshold_not_hamiltonian G A B hε0 hβ0 p γ hγ hbal hdirac hp hmany⟩

/-- **Non-vacuity of Corollary 1.3 (`K_{n, n}`)**: On `K_{n, n}` (`ε = 1/2`, `β = 2`), both the
upper threshold `(log n + log log n + γ n) / n` and lower threshold
`(log n + log log n - γ n) / n` (`γ n → ∞`) are realized cleanly. -/
theorem sharp_threshold_completeBipartite (γ : ℕ → ℝ) (hγ : Tendsto γ atTop atTop) :
    (∀ p : ℕ → unitInterval,
      (∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) + γ n) /
        (minDeg (completeBipartiteGraph (Fin n) (Fin n)) : ℝ) ≤ (p n : ℝ)) →
      Whp (fun n ↦ subgraphBinomial (completeBipartiteGraph (Fin n) (Fin n)) (p n))
        (fun n ↦ {H : SimpleGraph (Fin n ⊕ Fin n) | H.IsHamiltonian})) ∧
    (∀ p : ℕ → unitInterval,
      (∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤
        (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - γ n) /
          (minDeg (completeBipartiteGraph (Fin n) (Fin n)) : ℝ)) →
      Whp (fun n ↦ subgraphBinomial (completeBipartiteGraph (Fin n) (Fin n)) (p n))
        (fun n ↦ {H : SimpleGraph (Fin n ⊕ Fin n) | ¬ H.IsHamiltonian})) := by
  let G : ∀ n, SimpleGraph (Fin n ⊕ Fin n) := fun n ↦ completeBipartiteGraph (Fin n) (Fin n)
  let A : ∀ n, Finset (Fin n ⊕ Fin n) := fun _ ↦ Finset.univ.image Sum.inl
  let B : ∀ n, Finset (Fin n ⊕ Fin n) := fun _ ↦ Finset.univ.image Sum.inr
  have hdeg : ∀ n (v : Fin n ⊕ Fin n), deg (G n) v = n := fun n v ↦ by
    classical
    rw [deg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    rcases v with i | i
    · have heq : (G n).neighborFinset (Sum.inl i) =
          (Finset.univ : Finset (Fin n)).image Sum.inr := by
        ext y; rw [SimpleGraph.mem_neighborFinset]; rcases y with j | j <;> simp [G]
      rw [heq, Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_univ, Fintype.card_fin]
    · have heq : (G n).neighborFinset (Sum.inr i) =
          (Finset.univ : Finset (Fin n)).image Sum.inl := by
        ext y; rw [SimpleGraph.mem_neighborFinset]; rcases y with j | j <;> simp [G]
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_univ, Fintype.card_fin]
  have hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n :=
    Eventually.of_forall fun n ↦ by
      rw [isBalancedBipartite_def]
      refine ⟨⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun {x y} hadj ↦ ?_⟩,
        by ext x; rcases x with i | j <;> simp [A, B],
        by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
          Fintype.card_fin],
        by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
          Fintype.card_fin]⟩
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hxA) with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hxB) with ⟨_, _, h⟩; cases h
      · rcases x with i | i <;> rcases y with j | j <;> simp [G] at hadj
        · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
        · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n (1 / 2) :=
    Eventually.of_forall fun n v ↦ by rw [hdeg n v]; linarith
  obtain ⟨hup, hdn⟩ := sharp_threshold G A B (ε := 1 / 2) (by norm_num) hbal hdirac
  refine ⟨fun p hp ↦ hup p γ hγ hp, fun p hp ↦ hdn p γ (β := 2) (by norm_num) hγ hp ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1
  classical
  have hmin : minDeg (G n) = n := by
    rw [minDeg_eq_minDegree]
    have _ : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
    obtain ⟨v, _⟩ := (G n).exists_minimal_degree_vertex
    have hv := hdeg n v; rw [deg_eq_degree] at hv; omega
  have hfilt : ((Finset.univ : Finset (Fin n ⊕ Fin n)).filter fun v ↦
      deg (G n) v = minDeg (G n)) = Finset.univ := by
    ext v; simp [hdeg n v, hmin]
  rw [hfilt, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← two_mul, Nat.cast_mul,
    Nat.cast_ofNat]

end SharpThreshold

end Papers.arxiv_2606_11992
