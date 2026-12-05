module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04416.SampleCriterion

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Constructions

/-!
# Carathéodory Evaluation, Measurable Lexicographic Maximizers, and Abstract Criterion Roots

Formalization of Borel measurability for random evaluation `ω ↦ f ω (g ω)` of Carathéodory maps on
compact metric domains, an explicit Borel measurable lexicographic maximizer `lexSimplexMaximizer`
over `probSimplex K`, and the abstract monotone-criterion root selector `abstractCriterionRoot`
supporting sample sensitivity values and maximizers in Section 4.3 and Appendix B of Bekerman,
Mehta, Hasson, Robinson, Small, and Fogarty (`arXiv:2606.04416v1`), proved under standard Lean
axioms.

## Main declarations

- **Carathéodory random evaluation** (`measurable_comp_of_continuousOn_compact`): Borel
  measurability of `ω ↦ f ω (g ω)` for Carathéodory `f` and measurable `D`-valued `g`.
- **Measurable lexicographic simplex maximizer** (`lexSimplexMaximizer`,
  `lexSimplexMaximizer_mem_probSimplex`, `lexSimplexMaximizer_eq_sSup`,
  `measurable_lexSimplexMaximizer`): canonical Borel measurable argmax selector on $\Delta_+$.
- **Abstract monotone-criterion root** (`abstractCriterionRoot`, `existsUnique_abstractRoot`,
  `abstractRoot_eq_zero`, `lt_abstractRoot_iff_pos`, `abstractRoot_lt_iff_neg`,
  `abstractRoot_mem_Ioo`, `continuousOn_abstractRoot`, `measurable_abstractRoot`): existence,
  uniqueness, sign equivalences, samplewise continuity, and Borel measurability of roots on
  $[\Gamma_L, \Gamma_U]$.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Section 4.3 (lines 476--503)
  and Appendix B (lines 1185--1236, 1310--1370, 1718--1760).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Carathéodory Evaluation Measurability and Measurable Lexicographic Maximizer -/

section CaratheodorySelection

private noncomputable def piecewiseBallEval {Ω X : Type*} [PseudoMetricSpace X]
    (f : Ω → X → ℝ) (g : Ω → X) (δ : ℝ) : List X → Ω → ℝ
  | [], _ => 0
  | q :: qs, ω =>
      @ite ℝ (g ω ∈ Metric.ball q δ) (Classical.propDecidable _)
        (f ω q) (piecewiseBallEval f g δ qs ω)

private lemma measurable_piecewiseBallEval {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {D : Set X} {f : Ω → X → ℝ} (hf_meas : ∀ x ∈ D, Measurable (fun ω ↦ f ω x))
    {g : Ω → X} (hg_meas : Measurable g) (δ : ℝ) :
    ∀ L : List X, (∀ q ∈ L, q ∈ D) → Measurable (piecewiseBallEval f g δ L)
  | [], _ => measurable_const
  | q :: qs, hL => by
      have hball : MeasurableSet {ω | g ω ∈ Metric.ball q δ} :=
        Metric.isOpen_ball.measurableSet.preimage hg_meas
      exact Measurable.ite hball (hf_meas q (hL q List.mem_cons_self))
        (measurable_piecewiseBallEval hf_meas hg_meas δ qs
          fun q' hq' ↦ hL q' (List.mem_cons_of_mem q hq'))

private lemma exists_mem_of_piecewiseBallEval {Ω X : Type*} [PseudoMetricSpace X]
    {D : Set X} (f : Ω → X → ℝ) (g : Ω → X) (δ : ℝ) (ω : Ω) :
    ∀ L : List X, (∀ q ∈ L, q ∈ D) → (∃ q ∈ L, g ω ∈ Metric.ball q δ) →
      ∃ q ∈ D, dist (g ω) q < δ ∧ piecewiseBallEval f g δ L ω = f ω q
  | [], _, ⟨_, hmem, _⟩ => (List.not_mem_nil hmem).elim
  | q :: qs, hL, hex => by
      dsimp [piecewiseBallEval]
      by_cases h : g ω ∈ Metric.ball q δ
      · rw [ite_eq_left h]
        exact ⟨q, hL q List.mem_cons_self, Metric.mem_ball.mp h, rfl⟩
      · rw [ite_eq_right h]
        rcases hex with ⟨q', hq'mem, hq'ball⟩
        rcases List.mem_cons.mp hq'mem with rfl | hq'qs
        · exact (h hq'ball).elim
        · exact exists_mem_of_piecewiseBallEval f g δ ω qs
            (fun u hu ↦ hL u (List.mem_cons_of_mem q hu)) ⟨q', hq'qs, hq'ball⟩

/-- Random evaluation of a Carathéodory map `f : Ω → X → ℝ` along a Borel measurable selector
`g : Ω → X` valued in a compact set `D` is Borel measurable. -/
theorem measurable_comp_of_continuousOn_compact {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {D : Set X} (hD : IsCompact D) {f : Ω → X → ℝ}
    (hf_meas : ∀ x ∈ D, Measurable (fun ω ↦ f ω x))
    (hf_cont : ∀ ω, ContinuousOn (f ω) D)
    {g : Ω → X} (hg_meas : Measurable g) (hg_mem : ∀ ω, g ω ∈ D) :
    Measurable (fun ω ↦ f ω (g ω)) := by
  classical
  have hcov : ∀ m : ℕ, ∃ t : Finset D,
      D ⊆ ⋃ q ∈ t, Metric.ball (q : X) (((m : ℝ) + 1)⁻¹) := fun m ↦
    hD.elim_finite_subcover (fun q : D ↦ Metric.ball (q : X) (((m : ℝ) + 1)⁻¹))
      (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity)⟩
  let L : ℕ → List X := fun m ↦ (Classical.choose (hcov m)).toList.map Subtype.val
  have hL_mem : ∀ m, ∀ q ∈ L m, q ∈ D := by
    intro m q hq
    rcases List.mem_map.mp hq with ⟨⟨u, hu⟩, _, rfl⟩
    exact hu
  have hL_cov : ∀ m ω, ∃ q ∈ L m, g ω ∈ Metric.ball q (((m : ℝ) + 1)⁻¹) := by
    intro m ω
    have hsub := Classical.choose_spec (hcov m) (hg_mem ω)
    rcases Set.mem_iUnion₂.mp hsub with ⟨q, hqt, hball⟩
    exact ⟨q.1, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqt, rfl⟩, hball⟩
  refine measurable_of_tendsto_metrizable
    (fun m ↦ measurable_piecewiseBallEval hf_meas hg_meas (((m : ℝ) + 1)⁻¹) (L m) (hL_mem m))
    (tendsto_pi_nhds.mpr fun ω ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp (hf_cont ω) (g ω) (hg_mem ω) ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  rw [one_div] at hM
  refine ⟨M, fun m hm ↦ ?_⟩
  obtain ⟨q, hqD, hdist, heval⟩ := exists_mem_of_piecewiseBallEval f g (((m : ℝ) + 1)⁻¹) ω
    (L m) (hL_mem m) (hL_cov m ω)
  rw [heval]
  have hle : ((m : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
  exact hcont q hqD (by simpa [dist_comm] using hdist.trans_le (hle.trans hM.le))

private structure IsCaratheodoryPenalty {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (h : Ω → EuclideanSpace ℝ (Fin K) → ℝ) : Prop where
  meas : ∀ w ∈ probSimplex K, Measurable (fun ω ↦ h ω w)
  cont : ∀ ω, ContinuousOn (h ω) (probSimplex K)
  nonneg : ∀ ω, ∀ w ∈ probSimplex K, 0 ≤ h ω w
  zero : ∀ ω, ∃ w ∈ probSimplex K, h ω w = 0

/-- Supremum of a continuous functional `φ` over `{w ∈ probSimplex K | h ω w = 0}`. -/
noncomputable def zeroSetCoordSup {Ω : Type*} {K : ℕ}
    (h : Ω → EuclideanSpace ℝ (Fin K) → ℝ) (φ : EuclideanSpace ℝ (Fin K) → ℝ) (ω : Ω) : ℝ :=
  sSup (φ '' {w ∈ probSimplex K | h ω w = 0})

private lemma zeroSet_compact_nonempty {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {h : Ω → EuclideanSpace ℝ (Fin K) → ℝ} (hh : IsCaratheodoryPenalty h) (ω : Ω) :
    IsCompact {w ∈ probSimplex K | h ω w = 0} ∧
      {w ∈ probSimplex K | h ω w = 0}.Nonempty := by
  refine ⟨(isCompact_probSimplex K).of_isClosed_subset
    ((hh.cont ω).preimage_isClosed_of_isClosed (isClosed_probSimplex K) isClosed_singleton)
    (fun _ hw ↦ hw.1), ?_⟩
  obtain ⟨w₀, hw₀, hz₀⟩ := hh.zero ω
  exact ⟨w₀, hw₀, hz₀⟩

private lemma measurable_zeroSetCoordSup {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (hK : 0 < K)
    {h : Ω → EuclideanSpace ℝ (Fin K) → ℝ} (hh : IsCaratheodoryPenalty h)
    {φ : EuclideanSpace ℝ (Fin K) → ℝ} (hφ : Continuous φ) :
    Measurable (zeroSetCoordSup h φ) := by
  let g : ℕ → Ω → ℝ := fun j ω ↦
    sSup ((fun w ↦ φ w - ((j : ℝ) + 1) * h ω w) '' probSimplex K)
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    measurable_sSup_of_continuousOn (isCompact_probSimplex K) (probSimplex_nonempty hK)
      (fun w hw ↦ measurable_const.sub (measurable_const.mul (hh.meas w hw)))
      fun ω ↦ hφ.continuousOn.sub (continuousOn_const.mul (hh.cont ω))
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  obtain ⟨hZcomp, hZne⟩ := zeroSet_compact_nonempty hh ω
  obtain ⟨wStar, hwStar, hmaxZ⟩ := hZcomp.exists_isMaxOn hZne hφ.continuousOn
  have hc_eq : zeroSetCoordSup h φ ω = φ wStar :=
    le_antisymm (csSup_le (hZne.image _) fun _ ⟨w, hw, hy⟩ ↦ hy ▸ hmaxZ hw)
      (le_csSup (hZcomp.bddAbove_image hφ.continuousOn) ⟨wStar, hwStar, rfl⟩)
  have hc_le : ∀ j, zeroSetCoordSup h φ ω ≤ g j ω := fun j ↦ by
    have hcont_j : ContinuousOn (fun w ↦ φ w - ((j : ℝ) + 1) * h ω w) (probSimplex K) :=
      hφ.continuousOn.sub (continuousOn_const.mul (hh.cont ω))
    have hval : φ wStar - ((j : ℝ) + 1) * h ω wStar = zeroSetCoordSup h φ ω := by
      rw [hwStar.2, mul_zero, sub_zero, hc_eq]
    exact hval ▸ le_csSup ((isCompact_probSimplex K).bddAbove_image hcont_j) ⟨wStar, hwStar.1, rfl⟩
  have hg_anti : Antitone (fun j ↦ g j ω) := fun i j hij ↦ by
    refine csSup_le ((probSimplex_nonempty hK).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hcont_i : ContinuousOn (fun u ↦ φ u - ((i : ℝ) + 1) * h ω u) (probSimplex K) :=
      hφ.continuousOn.sub (continuousOn_const.mul (hh.cont ω))
    have hle_mul : ((i : ℝ) + 1) * h ω w ≤ ((j : ℝ) + 1) * h ω w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hij) (hh.nonneg ω w hw)
    exact (sub_le_sub_left hle_mul (φ w)).trans
      (le_csSup ((isCompact_probSimplex K).bddAbove_image hcont_i) ⟨w, hw, rfl⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  suffices hex : ∃ J : ℕ, g J ω < zeroSetCoordSup h φ ω + ε by
    obtain ⟨J, hJ⟩ := hex
    refine ⟨J, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hc_le j))]
    linarith [hg_anti hj]
  by_contra hnot
  push Not at hnot
  have hmax_seq : ∀ j : ℕ, ∃ u ∈ probSimplex K,
      zeroSetCoordSup h φ ω + ε ≤ φ u - ((j : ℝ) + 1) * h ω u := by
    intro j
    have hcont_j : ContinuousOn (fun u ↦ φ u - ((j : ℝ) + 1) * h ω u) (probSimplex K) :=
      hφ.continuousOn.sub (continuousOn_const.mul (hh.cont ω))
    obtain ⟨u, hu, hmax⟩ :=
      (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK) hcont_j
    have hsup : g j ω = φ u - ((j : ℝ) + 1) * h ω u :=
      le_antisymm (csSup_le ((probSimplex_nonempty hK).image _) fun _ ⟨v, hv, hy⟩ ↦ hy ▸ hmax hv)
        (le_csSup ((isCompact_probSimplex K).bddAbove_image hcont_j) ⟨u, hu, rfl⟩)
    exact ⟨u, hu, hsup ▸ hnot j⟩
  let u : ℕ → EuclideanSpace ℝ (Fin K) := fun j ↦ Classical.choose (hmax_seq j)
  have hu_mem : ∀ j, u j ∈ probSimplex K := fun j ↦ (Classical.choose_spec (hmax_seq j)).1
  have hu_ge : ∀ j, zeroSetCoordSup h φ ω + ε ≤ φ (u j) - ((j : ℝ) + 1) * h ω (u j) :=
    fun j ↦ (Classical.choose_spec (hmax_seq j)).2
  obtain ⟨wMax, _, hφMax⟩ :=
    (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK) hφ.continuousOn
  obtain ⟨ubar, hubar_mem, ψ, hψ_mono, hψ_tendsto⟩ :=
    (isCompact_probSimplex K).tendsto_subseq hu_mem
  have hh_tendsto0 : Tendsto (fun k ↦ h ω (u (ψ k))) atTop (nhds 0) := by
    refine squeeze_zero (g := fun k ↦ (φ wMax - zeroSetCoordSup h φ ω) / ((ψ k : ℝ) + 1))
      (fun k ↦ hh.nonneg ω (u (ψ k)) (hu_mem (ψ k))) (fun k ↦ ?_) ?_
    · have hpos : 0 < (ψ k : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hpos]
      have hφ_le : φ (u (ψ k)) ≤ φ wMax := hφMax (hu_mem (ψ k))
      linarith [hu_ge (ψ k)]
    · have hinv : Tendsto (fun k : ℕ ↦ (((ψ k : ℝ) + 1)⁻¹)) atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
          tendsto_natCast_atTop_atTop)).comp hψ_mono.tendsto_atTop
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := φ wMax - zeroSetCoordSup h φ ω)).mul
        hinv
  have hh_tendsto_bar : Tendsto (fun k ↦ h ω (u (ψ k))) atTop (nhds (h ω ubar)) :=
    ((hh.cont ω) ubar hubar_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hψ_tendsto, Eventually.of_forall fun k ↦ hu_mem (ψ k)⟩)
  have hubar_zero : h ω ubar = 0 := tendsto_nhds_unique hh_tendsto_bar hh_tendsto0
  have hubar_Z : ubar ∈ {w ∈ probSimplex K | h ω w = 0} := ⟨hubar_mem, hubar_zero⟩
  have hφ_ubar_le : φ ubar ≤ zeroSetCoordSup h φ ω :=
    le_csSup (hZcomp.bddAbove_image hφ.continuousOn) ⟨ubar, hubar_Z, rfl⟩
  have hφ_seq_ge : ∀ k, zeroSetCoordSup h φ ω + ε ≤ φ (u (ψ k)) := fun k ↦ by
    have hnn : 0 ≤ ((ψ k : ℝ) + 1) * h ω (u (ψ k)) :=
      mul_nonneg (by positivity) (hh.nonneg ω (u (ψ k)) (hu_mem (ψ k)))
    linarith [hu_ge (ψ k)]
  have hneg_le : -φ ubar ≤ -(zeroSetCoordSup h φ ω + ε) :=
    le_of_tendsto ((hφ.tendsto ubar).comp hψ_tendsto).neg
      (Eventually.of_forall fun k ↦ neg_le_neg (hφ_seq_ge k))
  linarith

/-- Totalized coordinate projection `w ↦ w m` for `m < K` and `0` otherwise. -/
noncomputable def coordProjOrZero (K m : ℕ) (w : EuclideanSpace ℝ (Fin K)) : ℝ :=
  if hm : m < K then w ⟨m, hm⟩ else 0

private lemma continuous_coordProjOrZero (K m : ℕ) : Continuous (coordProjOrZero K m) := by
  unfold coordProjOrZero
  split_ifs with hm
  · exact (EuclideanSpace.proj (⟨m, hm⟩ : Fin K)).continuous
  · exact continuous_const

/-- Stage-`m` lexicographic Carathéodory penalty on `probSimplex K`. -/
noncomputable def lexPenaltyStage {Ω : Type*} {K : ℕ}
    (F : Ω → EuclideanSpace ℝ (Fin K) → ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin K) → ℝ
  | 0 => fun ω w ↦ sSup ((F ω) '' probSimplex K) - F ω w
  | m + 1 => fun ω w ↦
      lexPenaltyStage F m ω w +
        |coordProjOrZero K m w - zeroSetCoordSup (lexPenaltyStage F m) (coordProjOrZero K m) ω|

private lemma isCaratheodoryPenalty_lexPenaltyStage {Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} (hK : 0 < K) {F : Ω → EuclideanSpace ℝ (Fin K) → ℝ}
    (hF_meas : ∀ w ∈ probSimplex K, Measurable (fun ω ↦ F ω w))
    (hF_cont : ∀ ω, ContinuousOn (F ω) (probSimplex K)) :
    ∀ m : ℕ, IsCaratheodoryPenalty (lexPenaltyStage F m)
  | 0 => by
      have hsup_meas := measurable_sSup_of_continuousOn (isCompact_probSimplex K)
        (probSimplex_nonempty hK) hF_meas hF_cont
      refine ⟨fun w hw ↦ hsup_meas.sub (hF_meas w hw),
        fun ω ↦ continuousOn_const.sub (hF_cont ω), fun ω w hw ↦ ?_, fun ω ↦ ?_⟩
      · exact sub_nonneg.mpr
          (le_csSup ((isCompact_probSimplex K).bddAbove_image (hF_cont ω)) ⟨w, hw, rfl⟩)
      · obtain ⟨w₀, hw₀, hmax⟩ :=
          (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK) (hF_cont ω)
        refine ⟨w₀, hw₀, sub_eq_zero.mpr (le_antisymm ?_ ?_)⟩
        · exact csSup_le ((probSimplex_nonempty hK).image _) fun _ ⟨u, hu, hy⟩ ↦ hy ▸ hmax hu
        · exact le_csSup ((isCompact_probSimplex K).bddAbove_image (hF_cont ω)) ⟨w₀, hw₀, rfl⟩
  | m + 1 => by
      have ih := isCaratheodoryPenalty_lexPenaltyStage hK hF_meas hF_cont m
      have hφ := continuous_coordProjOrZero K m
      have hc_meas := measurable_zeroSetCoordSup hK ih hφ
      refine ⟨fun w hw ↦ (ih.meas w hw).add (continuous_abs.measurable.comp
          ((measurable_const (a := coordProjOrZero K m w)).sub hc_meas)),
        fun ω ↦ (ih.cont ω).add (hφ.continuousOn.sub continuousOn_const).abs,
        fun ω w hw ↦ add_nonneg (ih.nonneg ω w hw) (abs_nonneg _), fun ω ↦ ?_⟩
      obtain ⟨hZcomp, hZne⟩ := zeroSet_compact_nonempty ih ω
      obtain ⟨wStar, hwStar, hmax⟩ := hZcomp.exists_isMaxOn hZne hφ.continuousOn
      have hc_eq : zeroSetCoordSup (lexPenaltyStage F m) (coordProjOrZero K m) ω =
          coordProjOrZero K m wStar :=
        le_antisymm (csSup_le (hZne.image _) fun _ ⟨u, hu, hy⟩ ↦ hy ▸ hmax hu)
          (le_csSup (hZcomp.bddAbove_image hφ.continuousOn) ⟨wStar, hwStar, rfl⟩)
      refine ⟨wStar, hwStar.1, ?_⟩
      dsimp [lexPenaltyStage]
      rw [hwStar.2, hc_eq, sub_self, abs_zero, add_zero]

private lemma lexPenaltyStage_eq_zero_iff {Ω : Type*} {K : ℕ}
    (F : Ω → EuclideanSpace ℝ (Fin K) → ℝ) (ω : Ω)
    (hF_cont : ContinuousOn (F ω) (probSimplex K)) :
    ∀ m : ℕ, ∀ {w : EuclideanSpace ℝ (Fin K)}, w ∈ probSimplex K →
      (lexPenaltyStage F m ω w = 0 ↔
        F ω w = sSup ((F ω) '' probSimplex K) ∧
          ∀ l < m, coordProjOrZero K l w =
            zeroSetCoordSup (lexPenaltyStage F l) (coordProjOrZero K l) ω)
  | 0, w, _ => by
      simp only [lexPenaltyStage, sub_eq_zero, eq_comm (a := sSup _), Nat.not_lt_zero,
        IsEmpty.forall_iff, implies_true, and_true]
  | m + 1, w, hw => by
      have hnonneg : ∀ r : ℕ, 0 ≤ lexPenaltyStage F r ω w := fun r ↦ by
        induction r with
        | zero =>
          exact sub_nonneg.mpr
            (le_csSup ((isCompact_probSimplex K).bddAbove_image hF_cont) ⟨w, hw, rfl⟩)
        | succ r ihr => exact add_nonneg ihr (abs_nonneg _)
      have hadd_zero : lexPenaltyStage F (m + 1) ω w = 0 ↔
          lexPenaltyStage F m ω w = 0 ∧
            coordProjOrZero K m w =
              zeroSetCoordSup (lexPenaltyStage F m) (coordProjOrZero K m) ω := by
        dsimp [lexPenaltyStage]
        refine ⟨fun hz ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, sub_self, abs_zero, add_zero]⟩
        have h1 : lexPenaltyStage F m ω w = 0 := by
          linarith [hnonneg m, abs_nonneg (coordProjOrZero K m w -
            zeroSetCoordSup (lexPenaltyStage F m) (coordProjOrZero K m) ω)]
        have h2 : |coordProjOrZero K m w -
            zeroSetCoordSup (lexPenaltyStage F m) (coordProjOrZero K m) ω| = 0 := by linarith
        exact ⟨h1, sub_eq_zero.mp (abs_eq_zero.mp h2)⟩
      rw [hadd_zero, lexPenaltyStage_eq_zero_iff F ω hF_cont m hw]
      refine ⟨fun ⟨⟨hF, hall⟩, hm⟩ ↦ ⟨hF, fun l hl ↦ ?_⟩,
        fun ⟨hF, hall⟩ ↦ ⟨⟨hF, fun l hl ↦ hall l (Nat.lt_succ_of_lt hl)⟩,
          hall m (Nat.lt_succ_self m)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
      · exact hall l hlt
      · exact hm

/-- Lexicographic maximizer of `F : Ω → EuclideanSpace ℝ (Fin K) → ℝ` over `probSimplex K`. -/
noncomputable def lexSimplexMaximizer {Ω : Type*} {K : ℕ}
    (F : Ω → EuclideanSpace ℝ (Fin K) → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k : Fin K ↦
    zeroSetCoordSup (lexPenaltyStage F k.1) (coordProjOrZero K k.1) ω

/-- Definitional unfolding of `lexSimplexMaximizer`. -/
theorem lexSimplexMaximizer_def {Ω : Type*} {K : ℕ}
    (F : Ω → EuclideanSpace ℝ (Fin K) → ℝ) (ω : Ω) :
    lexSimplexMaximizer F ω = WithLp.toLp 2 fun k : Fin K ↦
      zeroSetCoordSup (lexPenaltyStage F k.1) (coordProjOrZero K k.1) ω := rfl

private lemma exists_eq_lexSimplexMaximizer {Ω : Type*} {K : ℕ} (hK : 0 < K)
    {F : Ω → EuclideanSpace ℝ (Fin K) → ℝ}
    (hF_cont : ∀ ω, ContinuousOn (F ω) (probSimplex K)) (ω : Ω) :
    lexSimplexMaximizer F ω ∈ probSimplex K ∧
      F ω (lexSimplexMaximizer F ω) = sSup ((F ω) '' probSimplex K) := by
  let mΩ : MeasurableSpace Ω := ⊤
  have hF_meas : ∀ w ∈ probSimplex K, @Measurable Ω ℝ mΩ _ (fun ω' ↦ F ω' w) :=
    fun _ _ _ _ ↦ trivial
  have hpenK := @isCaratheodoryPenalty_lexPenaltyStage Ω mΩ K hK F hF_meas hF_cont K
  obtain ⟨wStar, hwStar, hzK⟩ := hpenK.zero ω
  obtain ⟨hFmax, hcoords⟩ := (lexPenaltyStage_eq_zero_iff F ω (hF_cont ω) K hwStar).mp hzK
  have heq : lexSimplexMaximizer F ω = wStar := by
    ext k
    have hk := hcoords k.1 k.2
    simp only [coordProjOrZero, dite_eq_left k.2] at hk
    simpa [lexSimplexMaximizer] using hk.symm
  rw [heq]
  exact ⟨hwStar, hFmax⟩

/-- Samplewise membership `lexSimplexMaximizer F ω ∈ probSimplex K`. -/
theorem lexSimplexMaximizer_mem_probSimplex {Ω : Type*} {K : ℕ} (hK : 0 < K)
    {F : Ω → EuclideanSpace ℝ (Fin K) → ℝ}
    (hF_cont : ∀ ω, ContinuousOn (F ω) (probSimplex K)) (ω : Ω) :
    lexSimplexMaximizer F ω ∈ probSimplex K :=
  (exists_eq_lexSimplexMaximizer hK hF_cont ω).1

/-- Samplewise attainment `F ω (lexSimplexMaximizer F ω) = sSup ((F ω) '' probSimplex K)`. -/
theorem lexSimplexMaximizer_eq_sSup {Ω : Type*} {K : ℕ} (hK : 0 < K)
    {F : Ω → EuclideanSpace ℝ (Fin K) → ℝ}
    (hF_cont : ∀ ω, ContinuousOn (F ω) (probSimplex K)) (ω : Ω) :
    F ω (lexSimplexMaximizer F ω) = sSup ((F ω) '' probSimplex K) :=
  (exists_eq_lexSimplexMaximizer hK hF_cont ω).2

/-- Borel measurability of `lexSimplexMaximizer F` for any Carathéodory family `F` on
`probSimplex K`. -/
theorem measurable_lexSimplexMaximizer {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (hK : 0 < K)
    {F : Ω → EuclideanSpace ℝ (Fin K) → ℝ}
    (hF_meas : ∀ w ∈ probSimplex K, Measurable (fun ω ↦ F ω w))
    (hF_cont : ∀ ω, ContinuousOn (F ω) (probSimplex K)) :
    Measurable (lexSimplexMaximizer F) :=
  (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp (Measurable.of_eval fun k : Fin K ↦
    measurable_zeroSetCoordSup hK
      (isCaratheodoryPenalty_lexPenaltyStage hK hF_meas hF_cont k.1)
      (continuous_coordProjOrZero K k.1))

end CaratheodorySelection

/-! ### 2. Abstract Monotone-Criterion Root Selector -/

section AbstractRoot

/-- Root selector on `Set.Icc Γ_L Γ_U` for a criterion `Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ`
and well-posedness event `E : Set Ω`, defaulting to `Γ_L` off `E` or outside `probSimplex K`. -/
noncomputable def abstractCriterionRoot {Ω : Type*} {K : ℕ} (E : Set Ω) (Γ_L Γ_U : ℝ)
    (Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (ω : Ω) (w : EuclideanSpace ℝ (Fin K)) : ℝ :=
  @dite ℝ (ω ∈ E ∧ w ∈ probSimplex K ∧ ∃ Γ ∈ Set.Icc Γ_L Γ_U, Ψ ω w Γ = 0)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h.2.2) (fun _ ↦ Γ_L)

/-- Off `E`, `abstractCriterionRoot` takes value `Γ_L`. -/
theorem abstractCriterionRoot_of_notMem {Ω : Type*} {K : ℕ} {E : Set Ω} {Γ_L Γ_U : ℝ}
    {Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {ω : Ω} (hω : ω ∉ E)
    (w : EuclideanSpace ℝ (Fin K)) :
    abstractCriterionRoot E Γ_L Γ_U Ψ ω w = Γ_L := by
  unfold abstractCriterionRoot
  exact dite_eq_right fun h ↦ hω h.1

/-- `abstractCriterionRoot` lies in `Set.Icc Γ_L Γ_U` whenever `Γ_L ≤ Γ_U`. -/
theorem abstractCriterionRoot_mem_Icc {Ω : Type*} {K : ℕ} (E : Set Ω) {Γ_L Γ_U : ℝ}
    (hΓ : Γ_L ≤ Γ_U) (Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (ω : Ω)
    (w : EuclideanSpace ℝ (Fin K)) :
    abstractCriterionRoot E Γ_L Γ_U Ψ ω w ∈ Set.Icc Γ_L Γ_U := by
  unfold abstractCriterionRoot
  by_cases h : ω ∈ E ∧ w ∈ probSimplex K ∧ ∃ Γ ∈ Set.Icc Γ_L Γ_U, Ψ ω w Γ = 0
  · rw [dite_eq_left h]
    exact (Classical.choose_spec h.2.2).1
  · rw [dite_eq_right h]
    exact left_mem_Icc.mpr hΓ

/-- Existence and uniqueness of a root in `Set.Icc Γ_L Γ_U` under strict antitonicity and endpoint
sign separation. -/
theorem existsUnique_abstractRoot {Ω : Type*} {K : ℕ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    {Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {ω : Ω}
    (hΨ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ Ψ ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U))
    (hinfL : 0 < sInf ((fun w ↦ Ψ ω w Γ_L) '' probSimplex K))
    (hsupU : sSup ((fun w ↦ Ψ ω w Γ_U) '' probSimplex K) < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    ∃! Γhat ∈ Set.Icc Γ_L Γ_U, Ψ ω w Γhat = 0 := by
  have hcont_w : ContinuousOn (Ψ ω w) (Set.Icc Γ_L Γ_U) :=
    hΨ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hΓm ↦ ⟨hw, hΓm⟩
  have hposL : 0 < Ψ ω w Γ_L := hinfL.trans_le (csInf_le ((isCompact_probSimplex K).bddBelow_image
    (hΨ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hu ↦ ⟨hu, left_mem_Icc.mpr hΓ.le⟩)) ⟨w, hw, rfl⟩)
  have hnegU : Ψ ω w Γ_U < 0 := (le_csSup ((isCompact_probSimplex K).bddAbove_image
    (hΨ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hu ↦ ⟨hu, right_mem_Icc.mpr hΓ.le⟩)) ⟨w, hw, rfl⟩).trans_lt hsupU
  obtain ⟨Γhat, hΓm, hneg0⟩ := intermediate_value_Icc hΓ.le hcont_w.neg
    ⟨neg_nonpos.mpr hposL.le, neg_nonneg.mpr hnegU.le⟩
  have hz : Ψ ω w Γhat = 0 := neg_eq_zero.mp hneg0
  exact ⟨Γhat, ⟨hΓm, hz⟩, fun Γ' ⟨hΓ'm, hΓ'z⟩ ↦
    (hanti w hw).injOn hΓ'm hΓm (hΓ'z.trans hz.symm)⟩

/-- On `E` and `w ∈ probSimplex K`, `abstractCriterionRoot` vanishes under `Ψ ω w`. -/
theorem abstractRoot_eq_zero {Ω : Type*} {K : ℕ} {E : Set Ω} {Γ_L Γ_U : ℝ}
    (hΓ : Γ_L < Γ_U) {Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {ω : Ω} (hω : ω ∈ E)
    (hΨ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ Ψ ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U))
    (hinfL : 0 < sInf ((fun w ↦ Ψ ω w Γ_L) '' probSimplex K))
    (hsupU : sSup ((fun w ↦ Ψ ω w Γ_U) '' probSimplex K) < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    Ψ ω w (abstractCriterionRoot E Γ_L Γ_U Ψ ω w) = 0 := by
  obtain ⟨Γhat, ⟨hΓm, hz⟩, _⟩ := existsUnique_abstractRoot hΓ hΨ_cont hanti hinfL hsupU hw
  have hex : ω ∈ E ∧ w ∈ probSimplex K ∧ ∃ Γ ∈ Set.Icc Γ_L Γ_U, Ψ ω w Γ = 0 :=
    ⟨hω, hw, Γhat, hΓm, hz⟩
  unfold abstractCriterionRoot
  rw [dite_eq_left hex]
  exact (Classical.choose_spec hex.2.2).2

/-- Uniqueness characterization of `abstractCriterionRoot` on `E`. -/
theorem abstractRoot_eq_of_eq_zero {Ω : Type*} {K : ℕ} {E : Set Ω} {Γ_L Γ_U : ℝ}
    {Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {ω : Ω} (hω : ω ∈ E)
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U))
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓm : Γ ∈ Set.Icc Γ_L Γ_U) (hz : Ψ ω w Γ = 0) :
    abstractCriterionRoot E Γ_L Γ_U Ψ ω w = Γ := by
  have hex : ω ∈ E ∧ w ∈ probSimplex K ∧ ∃ Γ' ∈ Set.Icc Γ_L Γ_U, Ψ ω w Γ' = 0 :=
    ⟨hω, hw, Γ, hΓm, hz⟩
  unfold abstractCriterionRoot
  rw [dite_eq_left hex]
  exact (hanti w hw).injOn (Classical.choose_spec hex.2.2).1 hΓm
    ((Classical.choose_spec hex.2.2).2.trans hz.symm)

/-- Strict positivity sign equivalence for `abstractCriterionRoot`. -/
theorem lt_abstractRoot_iff_pos {Ω : Type*} {K : ℕ} {E : Set Ω} {Γ_L Γ_U : ℝ}
    (hΓ : Γ_L < Γ_U) {Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {ω : Ω} (hω : ω ∈ E)
    (hΨ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ Ψ ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U))
    (hinfL : 0 < sInf ((fun w ↦ Ψ ω w Γ_L) '' probSimplex K))
    (hsupU : sSup ((fun w ↦ Ψ ω w Γ_U) '' probSimplex K) < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓm : Γ ∈ Set.Icc Γ_L Γ_U) :
    Γ < abstractCriterionRoot E Γ_L Γ_U Ψ ω w ↔ 0 < Ψ ω w Γ := by
  set r := abstractCriterionRoot E Γ_L Γ_U Ψ ω w
  have hr_m := abstractCriterionRoot_mem_Icc E hΓ.le Ψ ω w
  have hz := abstractRoot_eq_zero hΓ hω hΨ_cont hanti hinfL hsupU hw
  refine ⟨fun hlt ↦ by linarith [hanti w hw hΓm hr_m hlt], fun hpos ↦ ?_⟩
  rcases lt_trichotomy Γ r with hlt | rfl | hgt
  · exact hlt
  · linarith
  · linarith [hanti w hw hr_m hΓm hgt]

/-- Strict negativity sign equivalence for `abstractCriterionRoot`. -/
theorem abstractRoot_lt_iff_neg {Ω : Type*} {K : ℕ} {E : Set Ω} {Γ_L Γ_U : ℝ}
    (hΓ : Γ_L < Γ_U) {Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {ω : Ω} (hω : ω ∈ E)
    (hΨ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ Ψ ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U))
    (hinfL : 0 < sInf ((fun w ↦ Ψ ω w Γ_L) '' probSimplex K))
    (hsupU : sSup ((fun w ↦ Ψ ω w Γ_U) '' probSimplex K) < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓm : Γ ∈ Set.Icc Γ_L Γ_U) :
    abstractCriterionRoot E Γ_L Γ_U Ψ ω w < Γ ↔ Ψ ω w Γ < 0 := by
  set r := abstractCriterionRoot E Γ_L Γ_U Ψ ω w
  have hr_m := abstractCriterionRoot_mem_Icc E hΓ.le Ψ ω w
  have hz := abstractRoot_eq_zero hΓ hω hΨ_cont hanti hinfL hsupU hw
  refine ⟨fun hlt ↦ by linarith [hanti w hw hr_m hΓm hlt], fun hneg ↦ ?_⟩
  rcases lt_trichotomy r Γ with hlt | rfl | hgt
  · exact hlt
  · linarith
  · linarith [hanti w hw hΓm hr_m hgt]

/-- On `E` and `w ∈ probSimplex K`, `abstractCriterionRoot` lies in `Set.Ioo Γ_L Γ_U`. -/
theorem abstractRoot_mem_Ioo {Ω : Type*} {K : ℕ} {E : Set Ω} {Γ_L Γ_U : ℝ}
    (hΓ : Γ_L < Γ_U) {Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ} {ω : Ω} (hω : ω ∈ E)
    (hΨ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ Ψ ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hanti : ∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U))
    (hinfL : 0 < sInf ((fun w ↦ Ψ ω w Γ_L) '' probSimplex K))
    (hsupU : sSup ((fun w ↦ Ψ ω w Γ_U) '' probSimplex K) < 0)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    abstractCriterionRoot E Γ_L Γ_U Ψ ω w ∈ Set.Ioo Γ_L Γ_U := by
  have hposL : 0 < Ψ ω w Γ_L := hinfL.trans_le (csInf_le ((isCompact_probSimplex K).bddBelow_image
    (hΨ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hu ↦ ⟨hu, left_mem_Icc.mpr hΓ.le⟩)) ⟨w, hw, rfl⟩)
  have hnegU : Ψ ω w Γ_U < 0 := (le_csSup ((isCompact_probSimplex K).bddAbove_image
    (hΨ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hu ↦ ⟨hu, right_mem_Icc.mpr hΓ.le⟩)) ⟨w, hw, rfl⟩).trans_lt hsupU
  exact ⟨(lt_abstractRoot_iff_pos hΓ hω hΨ_cont hanti hinfL hsupU hw
      (left_mem_Icc.mpr hΓ.le)).mpr hposL,
    (abstractRoot_lt_iff_neg hΓ hω hΨ_cont hanti hinfL hsupU hw
      (right_mem_Icc.mpr hΓ.le)).mpr hnegU⟩

/-- Samplewise continuity of `abstractCriterionRoot E Γ_L Γ_U Ψ ω` on `probSimplex K`. -/
theorem continuousOn_abstractRoot {Ω : Type*} {K : ℕ} (E : Set Ω) {Γ_L Γ_U : ℝ}
    (hΓ : Γ_L < Γ_U) (Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ) (ω : Ω)
    (hΨ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ Ψ ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hE : ω ∈ E → (∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U)) ∧
      0 < sInf ((fun w ↦ Ψ ω w Γ_L) '' probSimplex K) ∧
      sSup ((fun w ↦ Ψ ω w Γ_U) '' probSimplex K) < 0) :
    ContinuousOn (abstractCriterionRoot E Γ_L Γ_U Ψ ω) (probSimplex K) := by
  by_cases hω : ω ∈ E
  · obtain ⟨hanti, hinfL, hsupU⟩ := hE hω
    rw [Metric.continuousOn_iff]
    intro w hw ε hε
    by_contra hnot
    push Not at hnot
    have hseq : ∀ m : ℕ, ∃ u ∈ probSimplex K, dist u w < ((m : ℝ) + 1)⁻¹ ∧
        ε ≤ dist (abstractCriterionRoot E Γ_L Γ_U Ψ ω u)
          (abstractCriterionRoot E Γ_L Γ_U Ψ ω w) :=
      fun m ↦ hnot ((m : ℝ) + 1)⁻¹ (by positivity)
    let u : ℕ → EuclideanSpace ℝ (Fin K) := fun m ↦ Classical.choose (hseq m)
    have hu_mem : ∀ m, u m ∈ probSimplex K := fun m ↦ (Classical.choose_spec (hseq m)).1
    have hu_dist : ∀ m, dist (u m) w < ((m : ℝ) + 1)⁻¹ :=
      fun m ↦ (Classical.choose_spec (hseq m)).2.1
    have hu_far : ∀ m, ε ≤ dist (abstractCriterionRoot E Γ_L Γ_U Ψ ω (u m))
        (abstractCriterionRoot E Γ_L Γ_U Ψ ω w) :=
      fun m ↦ (Classical.choose_spec (hseq m)).2.2
    have hu_tendsto : Tendsto u atTop (nhds w) := Metric.tendsto_atTop.mpr fun τ hτ ↦ by
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hτ
      rw [one_div] at hM
      exact ⟨M, fun m hm ↦ (hu_dist m).trans_le
        ((inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)).trans hM.le)⟩
    obtain ⟨Γbar, hΓbar_m, φ, hφ_mono, hφ_tendsto⟩ := isCompact_Icc.tendsto_subseq
      fun m ↦ abstractCriterionRoot_mem_Icc E hΓ.le Ψ ω (u m)
    have hpair : Tendsto (fun m ↦ (u (φ m), abstractCriterionRoot E Γ_L Γ_U Ψ ω (u (φ m))))
        atTop (nhds (w, Γbar)) :=
      (hu_tendsto.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_tendsto
    have hΨ_seq : Tendsto
        (fun m ↦ Ψ ω (u (φ m)) (abstractCriterionRoot E Γ_L Γ_U Ψ ω (u (φ m))))
        atTop (nhds (Ψ ω w Γbar)) :=
      (hΨ_cont (w, Γbar) ⟨hw, hΓbar_m⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hpair, Eventually.of_forall fun m ↦
          ⟨hu_mem (φ m), abstractCriterionRoot_mem_Icc E hΓ.le Ψ ω (u (φ m))⟩⟩)
    have hzero_seq : (fun m ↦ Ψ ω (u (φ m)) (abstractCriterionRoot E Γ_L Γ_U Ψ ω (u (φ m)))) =
        fun _ ↦ 0 := funext fun m ↦
      abstractRoot_eq_zero hΓ hω hΨ_cont hanti hinfL hsupU (hu_mem (φ m))
    have hz_bar : Ψ ω w Γbar = 0 := tendsto_nhds_unique (hzero_seq ▸ hΨ_seq) tendsto_const_nhds
    have hΓbar_eq : Γbar = abstractCriterionRoot E Γ_L Γ_U Ψ ω w :=
      (abstractRoot_eq_of_eq_zero hω hanti hw hΓbar_m hz_bar).symm
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hΓbar_eq ▸ hφ_tendsto) ε hε
    exact (hu_far (φ M)).not_gt (hM M le_rfl)
  · exact continuousOn_const.congr fun u _ ↦ abstractCriterionRoot_of_notMem hω u

/-- Pointwise Borel measurability of `ω ↦ abstractCriterionRoot E Γ_L Γ_U Ψ ω w`. -/
theorem measurable_abstractRoot {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (E : Set Ω) (hE_meas : MeasurableSet E) {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U)
    (Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    (hΨ_meas : ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (fun ω ↦ Ψ ω w Γ))
    (hΨ_cont : ∀ ω ∈ E, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ Ψ ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hE : ∀ ω ∈ E, (∀ u ∈ probSimplex K, StrictAntiOn (Ψ ω u) (Set.Icc Γ_L Γ_U)) ∧
      0 < sInf ((fun u ↦ Ψ ω u Γ_L) '' probSimplex K) ∧
      sSup ((fun u ↦ Ψ ω u Γ_U) '' probSimplex K) < 0) :
    Measurable (fun ω ↦ abstractCriterionRoot E Γ_L Γ_U Ψ ω w) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases htL : t < Γ_L
  · have heq : (fun ω ↦ abstractCriterionRoot E Γ_L Γ_U Ψ ω w) ⁻¹' Set.Iic t = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact htL.trans_le (abstractCriterionRoot_mem_Icc E hΓ.le Ψ ω w).1
    rw [heq]; exact MeasurableSet.empty
  · by_cases htU : Γ_U ≤ t
    · have heq : (fun ω ↦ abstractCriterionRoot E Γ_L Γ_U Ψ ω w) ⁻¹' Set.Iic t = Set.univ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (abstractCriterionRoot_mem_Icc E hΓ.le Ψ ω w).2.trans htU
      rw [heq]; exact MeasurableSet.univ
    · have htm : t ∈ Set.Icc Γ_L Γ_U := ⟨not_lt.mp htL, (not_le.mp htU).le⟩
      have heq : (fun ω ↦ abstractCriterionRoot E Γ_L Γ_U Ψ ω w) ⁻¹' Set.Iic t =
          Eᶜ ∪ (E ∩ {ω | Ψ ω w t ≤ 0}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff,
          Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hω : ω ∈ E
        · obtain ⟨hanti, hinfL, hsupU⟩ := hE ω hω
          simp only [hω, not_true_eq_false, false_or, true_and, ← not_lt]
          exact not_congr (lt_abstractRoot_iff_pos hΓ hω (hΨ_cont ω hω) hanti hinfL hsupU hw htm)
        · simp only [hω, not_false_eq_true, true_or, iff_true]
          rw [abstractCriterionRoot_of_notMem hω]; exact htm.1
      rw [heq]
      exact hE_meas.compl.union (hE_meas.inter (measurableSet_le (hΨ_meas t htm) measurable_const))

end AbstractRoot

end

end Papers.arxiv_2606_04416
