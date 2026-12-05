module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "The Riesz representation
   in submetric spaces and its probabilistic aspects", arXiv:2610.35661,
   https://arxiv.org/abs/2610.35661. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Sequences
public import Papers.arxiv_2610_35661.CouplingTopology
public import Papers.arxiv_2610_35661.HilbertWeakTopology
public import Papers.arxiv_2610_35661.RieszRepresentation
public import Papers.arxiv_2610_35661.SkorokhodParametrization
public import Papers.arxiv_2610_35661.Submetric

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Coincidence of Coupling Convergence on Metric Spaces, Convergence in Law, and Hilbert Spaces

Formalizes the remainder of Section 4 of Adam Jakubowski, *"The Riesz representation in submetric
spaces and its probabilistic aspects"* (`arXiv:2610.35661`).

## Main declarations

* `isTightMeasureSet_of_tendsto_probabilityMeasure`,
  `tendsto_couplingSequentialTopology_iff_tendsto_probabilityMeasure`,
  `couplingSequentialTopology_eq_seq_weak`, `couplingSequentialTopology_eq_induced_weak`:
  weak-convergence tightness and coincidence with `couplingSequentialTopology X` on metric spaces.
* `tightLaw`, `ConvergesInLawViaCoupling`, `ConvergesInLawAPosteriori`, `submetricLaw`,
  `submetricRandomElement_tendsto_couplingSequentialTopology_iff`: convergence in law via coupling.
* `isStronglyTight_of_tendsto_ae_weakSpace`, `IsRelativelyCompactCoupling`,
  `hilbert_weakSpace_uniformly_tauTight_iff_relativelyCompact`,
  `fernique_not_relativelyCompactCoupling`: Hilbert weak-limit tightness and Fernique corollary.

## Source correspondence

* L614–616, L626, Remark L650–662, Theorem L664–666 of Section 4.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_35661

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology unitInterval

noncomputable section

universe u v w

/-! ### Metric-space coincidence with weak convergence -/

/-- On an arbitrary metric space `X` (without completeness or separability), if a sequence
of individually tight Borel probability measures converges weakly in `ProbabilityMeasure X` to
a tight Borel probability measure `μ_inf`, then `{μ n | n : ℕ}` is uniformly tight. -/
theorem isTightMeasureSet_of_tendsto_probabilityMeasure_borel {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {μ_inf : ProbabilityMeasure X}
    (hμ : ∀ n, IsTightMeasureSet {(μ n : Measure X)})
    (hμ_inf : IsTightMeasureSet {(μ_inf : Measure X)})
    (htend : Tendsto μ atTop (𝓝 μ_inf)) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure X)) := by
  rw [isTightMeasureSet_range_iff_ofReal]
  intro ε hε
  obtain ⟨K₀, hK₀_comp, hK₀_meas⟩ :=
    (isTightMeasureSet_singleton_iff_ofReal (μ_inf : Measure X)).mp hμ_inf (ε / 4) (by positivity)
  let r : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by positivity
  have hr_anti : Antitone r := fun m₁ m₂ hm ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  let G : ℕ → Set X := fun m ↦ Metric.thickening (r m) K₀
  have hG_open : ∀ m : ℕ, IsOpen (G m) := fun _ ↦ Metric.isOpen_thickening
  have hK₀_G : ∀ m : ℕ, K₀ ⊆ G m := fun m ↦ Metric.self_subset_thickening (hr_pos m) K₀
  have hμ_inf_G : ∀ m : ℕ, (μ_inf : Measure X) (G m)ᶜ ≤ ENNReal.ofReal (ε / 4) := fun m ↦
    (measure_mono (compl_subset_compl.mpr (hK₀_G m))).trans hK₀_meas
  have hex_M : ∀ m : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      (μ n : Measure X) (G m)ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    intro m
    have hnhds : {Q : ProbabilityMeasure X |
        (μ_inf : Measure X) (G m) < (Q : Measure X) (G m) + ENNReal.ofReal (ε / 4)} ∈
        𝓝 μ_inf :=
      ProbabilityMeasure.toMeasure_add_pos_gt_mem_nhds μ_inf (hG_open m)
        (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4))
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend hnhds)
    refine ⟨M, fun n hn ↦ ?_⟩
    have hlt : (μ_inf : Measure X) (G m) < (μ n : Measure X) (G m) + ENNReal.ofReal (ε / 4) :=
      hM n hn
    have hcompl_real : ∀ Q : ProbabilityMeasure X,
        (Q : Measure X).real (G m) + (Q : Measure X).real (G m)ᶜ = 1 := fun Q ↦ by
      have hsum := measure_add_measure_compl (μ := (Q : Measure X)) (hG_open m).measurableSet
      rw [measure_univ] at hsum
      have hreal := congrArg ENNReal.toReal hsum
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one]
        at hreal
    have hle_real : (μ_inf : Measure X).real (G m) ≤ (μ n : Measure X).real (G m) + ε / 4 := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hlt.le
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h1
    have hinf_compl : (μ_inf : Measure X).real (G m)ᶜ ≤ ε / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hμ_inf_G m)
    have hn_compl : (μ n : Measure X).real (G m)ᶜ ≤ ε / 2 := by
      linarith [hcompl_real μ_inf, hcompl_real (μ n)]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ n : Measure X) (G m)ᶜ)]
    exact ENNReal.ofReal_le_ofReal hn_compl
  choose M hM_bound using hex_M
  let N : ℕ → ℕ := Nat.rec (M 0) fun m prev ↦ max (prev + 1) (M (m + 1))
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun m ↦
    lt_max_of_lt_left (Nat.lt_succ_self (N m))
  have hM_le_N : ∀ m : ℕ, M m ≤ N m := fun m ↦ by
    cases m with | zero => exact le_rfl | succ k => exact le_max_right _ _
  have hex_idx : ∀ n : ℕ, ∃ m : ℕ, n < N (m + 1) := fun n ↦
    ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hN_mono.id_le (n + 1))⟩
  let idx : ℕ → ℕ := fun n ↦ by
    classical
    exact Nat.find (hex_idx n)
  have hidx_lt : ∀ n : ℕ, n < N (idx n + 1) := fun n ↦ by
    classical
    exact Nat.find_spec (hex_idx n)
  have hN_le_idx : ∀ n : ℕ, N 0 ≤ n → N (idx n) ≤ n := fun n hn ↦ by
    classical
    cases h : idx n with
    | zero => exact hn
    | succ k => exact le_of_not_gt (Nat.find_min (hex_idx n) (by omega : k < idx n))
  have hidx_ge : ∀ M₀ n : ℕ, N M₀ ≤ n → M₀ ≤ idx n := fun M₀ n hn ↦ by
    by_contra! hlt
    exact (hidx_lt n).not_ge ((hN_mono.monotone (Nat.succ_le_of_lt hlt)).trans hn)
  have hex_K' : ∀ n : ℕ, ∃ C : Set X,
      IsCompact C ∧ (μ n : Measure X) Cᶜ ≤ ENNReal.ofReal ε :=
    fun n ↦ (isTightMeasureSet_singleton_iff_ofReal (μ n : Measure X)).mp (hμ n) ε hε
  choose K' hK'c hK'μ using hex_K'
  have hex_L : ∀ n : ℕ, ∃ C : Set X,
      IsCompact C ∧ (μ n : Measure X) Cᶜ ≤ ENNReal.ofReal (ε / 2) :=
    fun n ↦ (isTightMeasureSet_singleton_iff_ofReal (μ n : Measure X)).mp (hμ n) (ε / 2)
      (by positivity)
  choose L hLc hLμ using hex_L
  let K_tail : ℕ → Set X := fun n ↦ L n ∩ Metric.cthickening (r (idx n)) K₀
  have hK_tail_comp : ∀ n : ℕ, IsCompact (K_tail n) :=
    fun n ↦ (hLc n).inter_right Metric.isClosed_cthickening
  have hK_tail_meas : ∀ n : ℕ, N 0 ≤ n → (μ n : Measure X) (K_tail n)ᶜ ≤ ENNReal.ofReal ε := by
    intro n hn
    have hsub : (K_tail n)ᶜ ⊆ (L n)ᶜ ∪ (G (idx n))ᶜ := fun x hx ↦ by
      by_cases hxL : x ∈ L n
      · exact Or.inr fun hxG ↦ hx ⟨hxL, Metric.thickening_subset_cthickening (r (idx n)) K₀ hxG⟩
      · exact Or.inl hxL
    have hG_le : (μ n : Measure X) (G (idx n))ᶜ ≤ ENNReal.ofReal (ε / 2) :=
      hM_bound (idx n) n ((hM_le_N (idx n)).trans (hN_le_idx n hn))
    have hsum_eps : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add (hLμ n) hG_le).trans_eq hsum_eps))
  let K : Set X :=
    K₀ ∪ (⋃ n ∈ Finset.range (N 0), K' n) ∪ ⋃ (n : ℕ) (_ : N 0 ≤ n), K_tail n
  have hK_comp : IsCompact K := by
    classical
    rw [isCompact_iff_finite_subcover]
    intro ι U hU_open hcov
    obtain ⟨s₀, hs₀⟩ := hK₀_comp.elim_finite_subcover U hU_open
      ((subset_union_left.trans subset_union_left).trans hcov)
    let V : Set X := ⋃ i ∈ s₀, U i
    obtain ⟨δ, hδ_pos, hcthick⟩ :=
      hK₀_comp.exists_cthickening_subset_open (isOpen_biUnion fun i _ ↦ hU_open i) hs₀
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hδ_pos
    have htail_V : ∀ n : ℕ, N M₀ ≤ n → K_tail n ⊆ V := fun n hn ↦
      inter_subset_right.trans
        ((Metric.cthickening_mono ((hr_anti (hidx_ge M₀ n hn)).trans hM₀.le) K₀).trans hcthick)
    let K_rem : Set X :=
      (⋃ n ∈ Finset.range (N 0), K' n) ∪ ⋃ n ∈ Finset.Ico (N 0) (N M₀), K_tail n
    have hK_rem_comp : IsCompact K_rem :=
      ((Finset.finite_toSet _).isCompact_biUnion fun n _ ↦ hK'c n).union
        ((Finset.finite_toSet _).isCompact_biUnion fun n _ ↦ hK_tail_comp n)
    have hK_rem_cov : K_rem ⊆ ⋃ i, U i := by
      refine (union_subset (subset_union_right.trans subset_union_left) fun x hx ↦ ?_).trans hcov
      rcases mem_iUnion₂.mp hx with ⟨n, hn, hxn⟩
      exact subset_union_right (mem_iUnion₂.mpr ⟨n, (Finset.mem_Ico.mp hn).1, hxn⟩)
    obtain ⟨s₁, hs₁⟩ := hK_rem_comp.elim_finite_subcover U hU_open hK_rem_cov
    refine ⟨s₀ ∪ s₁, fun x hx ↦ ?_⟩
    have hx_sub : x ∈ V ∪ K_rem := by
      rcases hx with (hxK₀ | hx_head) | hx_tail
      · exact Or.inl (hs₀ hxK₀)
      · exact Or.inr (Or.inl hx_head)
      · rcases mem_iUnion₂.mp hx_tail with ⟨n, hn, hxn⟩
        rcases le_or_gt (N M₀) n with hn_ge | hn_lt
        · exact Or.inl (htail_V n hn_ge hxn)
        · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨n, Finset.mem_Ico.mpr ⟨hn, hn_lt⟩, hxn⟩))
    rcases hx_sub with hxV | hxRem
    · rcases mem_iUnion₂.mp hxV with ⟨i, hi, hxi⟩
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_left s₁ hi, hxi⟩
    · rcases mem_iUnion₂.mp (hs₁ hxRem) with ⟨i, hi, hxi⟩
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_right s₀ hi, hxi⟩
  refine ⟨K, hK_comp, fun n ↦ ?_⟩
  rcases lt_or_ge n (N 0) with hn | hn
  · have hsub : K' n ⊆ K := fun x hx ↦
      subset_union_left (subset_union_right (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, hx⟩))
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans (hK'μ n)
  · have hsub : K_tail n ⊆ K := fun x hx ↦ subset_union_right (mem_iUnion₂.mpr ⟨n, hn, hx⟩)
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans (hK_tail_meas n hn)

/-- On an arbitrary metric space `X` (without completeness or separability), any weakly convergent
sequence of `TightProbMeasure X` measures is uniformly tight. -/
theorem isTightMeasureSet_of_tendsto_probabilityMeasure {X : Type u} [MetricSpace X]
    {μ : ℕ → TightProbMeasure X} {μ_inf : TightProbMeasure X}
    (htend :
      let _ : MeasurableSpace X := borel X
      have _ : BorelSpace X := ⟨rfl⟩
      Tendsto (fun n ↦ (μ n).toProbabilityMeasure) atTop (𝓝 μ_inf.toProbabilityMeasure)) :
    @IsTightMeasureSet X (borel X) _ (Set.range fun n ↦ (μ n).toMeasure) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have htight := isTightMeasureSet_of_tendsto_probabilityMeasure_borel
    (μ := fun n ↦ (μ n).toProbabilityMeasure) (μ_inf := μ_inf.toProbabilityMeasure)
    (fun n ↦ by simpa only [TightProbMeasure.toProbabilityMeasure_coe] using (μ n).isTight)
    (by simpa only [TightProbMeasure.toProbabilityMeasure_coe] using μ_inf.isTight)
    (by dsimp only at htend; exact htend)
  simpa only [TightProbMeasure.toProbabilityMeasure_coe] using htight

/-- On any metric space `X`, convergence in `couplingSequentialTopology X` coincides with weak
convergence in `ProbabilityMeasure X`. -/
theorem tendsto_couplingSequentialTopology_iff_tendsto_probabilityMeasure
    {X : Type u} [MetricSpace X] (μ : ℕ → TightProbMeasure X) (μ_inf : TightProbMeasure X) :
    Tendsto μ atTop (@nhds (TightProbMeasure X) (couplingSequentialTopology X) μ_inf) ↔
      let _ : MeasurableSpace X := borel X
      have _ : BorelSpace X := ⟨rfl⟩
      Tendsto (fun n ↦ (μ n).toProbabilityMeasure) atTop (𝓝 μ_inf.toProbabilityMeasure) := by
  have hsub : IsSubmetricSpace X := isSubmetricSpace_of_metrizableSpace X
  let _ : MeasurableSpace X := borel X
  have hb : BorelSpace X := ⟨rfl⟩
  constructor
  · intro htend
    dsimp only
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [tendsto_nhds]
    intro U hU hfU
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop,
        ∫ x, f x ∂((μ n).toProbabilityMeasure : @Measure X (borel X)) ∉ U :=
      Filter.not_eventually.mp hnot
    obtain ⟨φ, hφ_mono, hφ_nmem⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨ψ, -, hconv⟩ :=
      (tendsto_couplingSequentialTopology_iff hsub μ μ_inf).mp htend φ hφ_mono
    have hint_lim := convergesViaCoupling_imp_tendsto_integral hconv f
    have hfU' : @MeasureTheory.integral X ℝ _ _ (borel X) μ_inf.toMeasure (fun x ↦ f x) ∈ U := by
      simpa only [TightProbMeasure.toProbabilityMeasure_coe] using hfU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hint_lim (hU.mem_nhds hfU'))
    have hN' := hN N le_rfl
    dsimp only [Function.comp_apply] at hN'
    have hmem : ∫ x, f x ∂((μ (φ (ψ N))).toProbabilityMeasure : @Measure X (borel X)) ∈ U := by
      simpa only [TightProbMeasure.toProbabilityMeasure_coe] using hN'
    exact hφ_nmem (ψ N) hmem
  · intro htend
    dsimp only at htend
    rw [tendsto_couplingSequentialTopology_iff hsub]
    intro φ hφ_mono
    have hcomp_tend : Tendsto (fun k ↦ (μ (φ k)).toProbabilityMeasure) atTop
        (𝓝 μ_inf.toProbabilityMeasure) := htend.comp hφ_mono.tendsto_atTop
    have htight : @IsTightMeasureSet X (borel X) _ (Set.range fun k ↦ (μ (φ k)).toMeasure) :=
      isTightMeasureSet_of_tendsto_probabilityMeasure hcomp_tend
    obtain ⟨ψ, κ, hψ_mono, hconv⟩ :=
      exists_subseq_convergesViaCoupling_of_uniformly_tauTight hsub (μ ∘ φ) htight
    have hκ_eq : κ = μ_inf := by
      refine TightProbMeasure.eq_of_forall_integral_eq hsub fun f ↦ ?_
      have h1 := convergesViaCoupling_imp_tendsto_integral hconv f
      have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
        (hcomp_tend.comp hψ_mono.tendsto_atTop)) f
      have h2' : Tendsto
          (fun n ↦ @MeasureTheory.integral X ℝ _ _ (borel X) ((μ ∘ φ ∘ ψ) n).toMeasure
            (fun x ↦ f x)) atTop
          (𝓝 (@MeasureTheory.integral X ℝ _ _ (borel X) μ_inf.toMeasure (fun x ↦ f x))) := by
        simpa only [TightProbMeasure.toProbabilityMeasure_coe, Function.comp_apply] using h2
      exact tendsto_nhds_unique h1 h2'
    subst hκ_eq
    exact ⟨ψ, hψ_mono, hconv⟩

/-- On any metric space `X`, a set `F : Set (TightProbMeasure X)` is closed in
`couplingSequentialTopology X` if and only if it is closed under sequences converging weakly in
`ProbabilityMeasure X`. -/
theorem couplingSequentialTopology_eq_seq_weak {X : Type u} [MetricSpace X]
    {F : Set (TightProbMeasure X)} :
    @IsClosed (TightProbMeasure X) (couplingSequentialTopology X) F ↔
      ∀ (s : ℕ → TightProbMeasure X) (μ : TightProbMeasure X),
        (∀ n, s n ∈ F) →
        (let _ : MeasurableSpace X := borel X
         have _ : BorelSpace X := ⟨rfl⟩
         Tendsto (fun n ↦ (s n).toProbabilityMeasure) atTop (𝓝 μ.toProbabilityMeasure)) →
        μ ∈ F := by
  let _ : TopologicalSpace (TightProbMeasure X) := couplingSequentialTopology X
  have _ : SequentialSpace (TightProbMeasure X) := sequentialSpace_couplingSequentialTopology X
  rw [← isSeqClosed_iff_isClosed]
  constructor
  · intro hseq s μ hs htend
    exact hseq hs
      ((tendsto_couplingSequentialTopology_iff_tendsto_probabilityMeasure s μ).mpr htend)
  · intro hweak s μ hs htend
    exact hweak s μ hs
      ((tendsto_couplingSequentialTopology_iff_tendsto_probabilityMeasure s μ).mp htend)

private lemma tendsto_induced_prob_iff {X : Type u} [MetricSpace X]
    (s : ℕ → TightProbMeasure X) (μ : TightProbMeasure X) :
    let _ : MeasurableSpace X := borel X
    have _ : BorelSpace X := ⟨rfl⟩
    Tendsto s atTop (@nhds (TightProbMeasure X)
      (TopologicalSpace.induced TightProbMeasure.toProbabilityMeasure inferInstance) μ) ↔
    let _ : MeasurableSpace X := borel X
    have _ : BorelSpace X := ⟨rfl⟩
    Tendsto (fun n ↦ (s n).toProbabilityMeasure) atTop (𝓝 μ.toProbabilityMeasure) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let _ : TopologicalSpace (TightProbMeasure X) :=
    TopologicalSpace.induced TightProbMeasure.toProbabilityMeasure inferInstance
  have hind : Topology.IsInducing (TightProbMeasure.toProbabilityMeasure (X := X)) := ⟨rfl⟩
  exact hind.tendsto_nhds_iff

private lemma isClosed_mem_of_tendsto_top {P : Type*} (τ : TopologicalSpace P)
    {F : Set P} (hF : @IsClosed P τ F) {s : ℕ → P} {μ : P}
    (htend : Tendsto s atTop (@nhds P τ μ)) (hs : ∀ n, s n ∈ F) : μ ∈ F := by
  let _ : TopologicalSpace P := τ
  exact hF.mem_of_tendsto htend (Eventually.of_forall hs)

/-- On any metric space `X`, `couplingSequentialTopology X` is at least as fine as the weak
convergence topology induced by `TightProbMeasure.toProbabilityMeasure`. -/
theorem couplingSequentialTopology_le_induced_weak (X : Type u) [MetricSpace X] :
    couplingSequentialTopology X ≤
      let _ : MeasurableSpace X := borel X
      have _ : BorelSpace X := ⟨rfl⟩
      TopologicalSpace.induced
        (TightProbMeasure.toProbabilityMeasure (X := X)) inferInstance := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let τ_w : TopologicalSpace (TightProbMeasure X) :=
    TopologicalSpace.induced (TightProbMeasure.toProbabilityMeasure (X := X)) inferInstance
  rw [TopologicalSpace.le_def]
  intro U hU
  rw [← @isClosed_compl_iff (TightProbMeasure X) (couplingSequentialTopology X),
    couplingSequentialTopology_eq_seq_weak]
  have hF_closed : @IsClosed (TightProbMeasure X) τ_w Uᶜ :=
    @IsOpen.isClosed_compl (TightProbMeasure X) τ_w U hU
  intro s μ hsF htend
  exact isClosed_mem_of_tendsto_top τ_w hF_closed
    ((tendsto_induced_prob_iff s μ).mpr htend) hsF

/-- On any separable metric space `X`, `couplingSequentialTopology X` coincides with the topology
induced from weak convergence in `ProbabilityMeasure X`. -/
theorem couplingSequentialTopology_eq_induced_weak (X : Type u) [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] :
    couplingSequentialTopology X =
      let _ : MeasurableSpace X := borel X
      have _ : BorelSpace X := ⟨rfl⟩
      TopologicalSpace.induced
        (TightProbMeasure.toProbabilityMeasure (X := X)) inferInstance := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let τ_w : TopologicalSpace (TightProbMeasure X) :=
    TopologicalSpace.induced (TightProbMeasure.toProbabilityMeasure (X := X)) inferInstance
  have hseq_w : @SequentialSpace (TightProbMeasure X) τ_w := by
    have _ : MetrizableSpace (ProbabilityMeasure X) := inferInstance
    let _ : TopologicalSpace (TightProbMeasure X) := τ_w
    have hind : Topology.IsInducing (TightProbMeasure.toProbabilityMeasure (X := X)) := ⟨rfl⟩
    have _ : FrechetUrysohnSpace (TightProbMeasure X) := hind.frechetUrysohnSpace
    exact FrechetUrysohnSpace.to_sequentialSpace
  refine le_antisymm (couplingSequentialTopology_le_induced_weak X) ?_
  rw [TopologicalSpace.le_def]
  intro U hU
  rw [← @isClosed_compl_iff (TightProbMeasure X) τ_w, ← @isSeqClosed_iff_isClosed _ τ_w hseq_w]
  have hF_closed : @IsClosed (TightProbMeasure X) (couplingSequentialTopology X) Uᶜ :=
    @IsOpen.isClosed_compl (TightProbMeasure X) (couplingSequentialTopology X) U hU
  intro s μ hsF htend_w
  exact isClosed_mem_of_tendsto_top (couplingSequentialTopology X) hF_closed
    ((tendsto_couplingSequentialTopology_iff_tendsto_probabilityMeasure s μ).mpr
      ((tendsto_induced_prob_iff s μ).mp htend_w)) hsF

/-! ### Convergence in law via coupling and submetric random elements -/

/-- Package the `τ`-tight Borel pushforward law of a Borel random element `Z : Ω → X` as a
`TightProbMeasure X`. -/
def tightLaw {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : Type*} [TopologicalSpace X] (Z : Ω → X)
    (hZ : @Measurable Ω X mΩ (borel X) Z)
    (htight : @IsTightMeasureSet X (borel X) _ {@Measure.map Ω X mΩ (borel X) Z ℙ}) :
    TightProbMeasure X where
  toMeasure := @Measure.map Ω X mΩ (borel X) Z ℙ
  isProbabilityMeasure' := by
    let _ : MeasurableSpace X := borel X
    exact (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  isTight' := htight

/-- Underlying Borel measure of `tightLaw`. -/
@[simp]
theorem tightLaw_toMeasure {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X : Type*} [TopologicalSpace X] (Z : Ω → X)
    (hZ : @Measurable Ω X mΩ (borel X) Z)
    (htight : @IsTightMeasureSet X (borel X) _ {@Measure.map Ω X mΩ (borel X) Z ℙ}) :
    (tightLaw ℙ Z hZ htight).toMeasure = @Measure.map Ω X mΩ (borel X) Z ℙ := by
  unfold tightLaw
  rfl

/-- Set-evaluation formula for `tightLaw`. -/
theorem tightLaw_toMeasure_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {X : Type*} [TopologicalSpace X] (Z : Ω → X)
    (hZ : @Measurable Ω X mΩ (borel X) Z)
    (htight : @IsTightMeasureSet X (borel X) _ {@Measure.map Ω X mΩ (borel X) Z ℙ})
    (s : Set X) :
    (tightLaw ℙ Z hZ htight).toMeasure s = @Measure.map Ω X mΩ (borel X) Z ℙ s := by
  rw [tightLaw_toMeasure]

/-- A sequence of Borel random elements `Z n : Ω n → X` **converges in law via coupling** to
`Z₀ : Ω₀ → X` (`X_n ⇉_{D(τ)} X_0`) if on some probability space `(Ω', ℙ')` there exists a coupling
`(Y n, Y₀)` having the same Borel laws as `(Z n, Z₀)` and converging almost surely in compacts. -/
def ConvergesInLawViaCoupling {X : Type u} [TopologicalSpace X]
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] (ℙ : ∀ n, Measure (Ω n))
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] (ℙ₀ : Measure Ω₀)
    (Z : ∀ n, Ω n → X) (Z₀ : Ω₀ → X) : Prop :=
  ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (ℙ' : Measure Ω') (_ : IsProbabilityMeasure ℙ')
    (Y : ℕ → Ω' → X) (Y₀ : Ω' → X),
      (∀ n, @Measurable Ω' X _ (borel X) (Y n)) ∧
      @Measurable Ω' X _ (borel X) Y₀ ∧
      (∀ n, @Measure.map Ω' X _ (borel X) (Y n) ℙ' =
        @Measure.map (Ω n) X (mΩ n) (borel X) (Z n) (ℙ n)) ∧
      @Measure.map Ω' X _ (borel X) Y₀ ℙ' =
        @Measure.map Ω₀ X mΩ₀ (borel X) Z₀ ℙ₀ ∧
      TendstoAEInCompacts ℙ' Y Y₀

/-- Unfolding characterization of `ConvergesInLawViaCoupling`. -/
@[simp]
theorem convergesInLawViaCoupling_iff {X : Type u} [TopologicalSpace X]
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] (ℙ : ∀ n, Measure (Ω n))
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] (ℙ₀ : Measure Ω₀)
    (Z : ∀ n, Ω n → X) (Z₀ : Ω₀ → X) :
    ConvergesInLawViaCoupling ℙ ℙ₀ Z Z₀ ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (ℙ' : Measure Ω') (_ : IsProbabilityMeasure ℙ')
        (Y : ℕ → Ω' → X) (Y₀ : Ω' → X),
          (∀ n, @Measurable Ω' X _ (borel X) (Y n)) ∧
          @Measurable Ω' X _ (borel X) Y₀ ∧
          (∀ n, @Measure.map Ω' X _ (borel X) (Y n) ℙ' =
            @Measure.map (Ω n) X (mΩ n) (borel X) (Z n) (ℙ n)) ∧
          @Measure.map Ω' X _ (borel X) Y₀ ℙ' =
            @Measure.map Ω₀ X mΩ₀ (borel X) Z₀ ℙ₀ ∧
          TendstoAEInCompacts ℙ' Y Y₀ :=
  Iff.rfl

/-- Equivalence between `ConvergesInLawViaCoupling` and `ConvergesViaCoupling` on the induced
`TightProbMeasure X` laws. -/
theorem convergesInLawViaCoupling_iff_convergesViaCoupling {X : Type u} [TopologicalSpace X]
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] (ℙ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ℙ n)]
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] (ℙ₀ : Measure Ω₀) [IsProbabilityMeasure ℙ₀]
    (Z : ∀ n, Ω n → X) (Z₀ : Ω₀ → X)
    (hZ : ∀ n, @Measurable (Ω n) X (mΩ n) (borel X) (Z n))
    (hZ₀ : @Measurable Ω₀ X mΩ₀ (borel X) Z₀)
    (htight : ∀ n, @IsTightMeasureSet X (borel X) _
      {@Measure.map (Ω n) X (mΩ n) (borel X) (Z n) (ℙ n)})
    (htight₀ : @IsTightMeasureSet X (borel X) _
      {@Measure.map Ω₀ X mΩ₀ (borel X) Z₀ ℙ₀}) :
    ConvergesInLawViaCoupling ℙ ℙ₀ Z Z₀ ↔
      ConvergesViaCoupling (fun n ↦ tightLaw (ℙ n) (Z n) (hZ n) (htight n))
        (tightLaw ℙ₀ Z₀ hZ₀ htight₀) := by
  rw [convergesInLawViaCoupling_iff, convergesViaCoupling_iff]
  simp only [tightLaw_toMeasure]

/-- Lift a coupling of Borel random elements from any probability space `(Ω' : Type u')` in a
submetric space `(X, τ)` to `ConvergesInLawViaCoupling`. -/
theorem convergesInLawViaCoupling_of_coupling {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X)
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] (ℙ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ℙ n)]
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] (ℙ₀ : Measure Ω₀) [IsProbabilityMeasure ℙ₀]
    {Z : ∀ n, Ω n → X} {Z₀ : Ω₀ → X}
    (hZ : ∀ n, @Measurable (Ω n) X (mΩ n) (borel X) (Z n))
    (hZ₀ : @Measurable Ω₀ X mΩ₀ (borel X) Z₀)
    (htight : ∀ n, @IsTightMeasureSet X (borel X) _
      {@Measure.map (Ω n) X (mΩ n) (borel X) (Z n) (ℙ n)})
    (htight₀ : @IsTightMeasureSet X (borel X) _
      {@Measure.map Ω₀ X mΩ₀ (borel X) Z₀ ℙ₀})
    {Ω' : Type*} [MeasurableSpace Ω'] (ℙ' : Measure Ω') [IsProbabilityMeasure ℙ']
    (Y : ℕ → Ω' → X) (Y₀ : Ω' → X)
    (hY : ∀ n, @Measurable Ω' X _ (borel X) (Y n))
    (hY₀ : @Measurable Ω' X _ (borel X) Y₀)
    (hmap : ∀ n, @Measure.map Ω' X _ (borel X) (Y n) ℙ' =
      @Measure.map (Ω n) X (mΩ n) (borel X) (Z n) (ℙ n))
    (hmap₀ : @Measure.map Ω' X _ (borel X) Y₀ ℙ' =
      @Measure.map Ω₀ X mΩ₀ (borel X) Z₀ ℙ₀)
    (hconv : TendstoAEInCompacts ℙ' Y Y₀) :
    ConvergesInLawViaCoupling ℙ ℙ₀ Z Z₀ := by
  rw [convergesInLawViaCoupling_iff_convergesViaCoupling ℙ ℙ₀ Z Z₀ hZ hZ₀ htight htight₀]
  exact convergesViaCoupling_of_coupling hsub ℙ' Y Y₀ hY hY₀
    (fun n ↦ (hmap n).trans (tightLaw_toMeasure _ _ _ _).symm)
    (hmap₀.trans (tightLaw_toMeasure _ _ _ _).symm) hconv

/-- A sequence of Borel random elements `Z n : Ω n → X` **converges in law a posteriori** to
`Z₀ : Ω₀ → X` (`X_n *⇉_{D(τ)} X_0`) if every subsequence admits a further subsequence
converging in law via coupling to `Z₀`. -/
def ConvergesInLawAPosteriori {X : Type u} [TopologicalSpace X]
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] (ℙ : ∀ n, Measure (Ω n))
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] (ℙ₀ : Measure Ω₀)
    (Z : ∀ n, Ω n → X) (Z₀ : Ω₀ → X) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ConvergesInLawViaCoupling (fun k ↦ ℙ (φ (ψ k))) ℙ₀ (fun k ↦ Z (φ (ψ k))) Z₀

/-- Unfolding characterization of `ConvergesInLawAPosteriori`. -/
@[simp]
theorem convergesInLawAPosteriori_iff {X : Type u} [TopologicalSpace X]
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] (ℙ : ∀ n, Measure (Ω n))
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] (ℙ₀ : Measure Ω₀)
    (Z : ∀ n, Ω n → X) (Z₀ : Ω₀ → X) :
    ConvergesInLawAPosteriori ℙ ℙ₀ Z Z₀ ↔
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ConvergesInLawViaCoupling (fun k ↦ ℙ (φ (ψ k))) ℙ₀ (fun k ↦ Z (φ (ψ k))) Z₀ :=
  Iff.rfl

/-- A priori convergence in law via coupling implies a posteriori convergence in law. -/
theorem ConvergesInLawViaCoupling.convergesInLawAPosteriori {X : Type u} [TopologicalSpace X]
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] {ℙ : ∀ n, Measure (Ω n)}
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] {ℙ₀ : Measure Ω₀}
    {Z : ∀ n, Ω n → X} {Z₀ : Ω₀ → X}
    (h : ConvergesInLawViaCoupling ℙ ℙ₀ Z Z₀) :
    ConvergesInLawAPosteriori ℙ ℙ₀ Z Z₀ := by
  intro φ hφ
  obtain ⟨Ω', mΩ', ℙ', hℙ', Y, Y₀, hY, hY₀, hmap, hmap₀, hconv⟩ :=
    (convergesInLawViaCoupling_iff ℙ ℙ₀ Z Z₀).mp h
  refine ⟨id, strictMono_id, (convergesInLawViaCoupling_iff _ ℙ₀ _ Z₀).mpr
    ⟨Ω', mΩ', ℙ', hℙ', fun k ↦ Y (φ k), Y₀, fun k ↦ hY (φ k), hY₀, fun k ↦ hmap (φ k), hmap₀,
      (tendstoAEInCompacts_iff ℙ' (fun k ↦ Y (φ k)) Y₀).mpr ⟨?_, fun ε hε ↦ ?_⟩⟩⟩
  · filter_upwards [hconv.ae_tendsto] with ω hω
    exact hω.comp hφ.tendsto_atTop
  · obtain ⟨K, hKc, hK_prob⟩ := hconv.strong_tightness hε
    exact ⟨K, hKc, hK_prob.trans_le (measure_mono fun ω hω k ↦ hω (φ k))⟩

/-- In a submetric space, `ConvergesInLawAPosteriori` is equivalent to topological convergence of
the `TightProbMeasure X` pushforward laws in `couplingSequentialTopology X`. -/
theorem convergesInLawAPosteriori_iff_tendsto_couplingSequentialTopology
    {X : Type u} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] (ℙ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ℙ n)]
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] (ℙ₀ : Measure Ω₀) [IsProbabilityMeasure ℙ₀]
    (Z : ∀ n, Ω n → X) (Z₀ : Ω₀ → X)
    (hZ : ∀ n, @Measurable (Ω n) X (mΩ n) (borel X) (Z n))
    (hZ₀ : @Measurable Ω₀ X mΩ₀ (borel X) Z₀)
    (htight : ∀ n, @IsTightMeasureSet X (borel X) _
      {@Measure.map (Ω n) X (mΩ n) (borel X) (Z n) (ℙ n)})
    (htight₀ : @IsTightMeasureSet X (borel X) _
      {@Measure.map Ω₀ X mΩ₀ (borel X) Z₀ ℙ₀}) :
    ConvergesInLawAPosteriori ℙ ℙ₀ Z Z₀ ↔
      Tendsto (fun n ↦ tightLaw (ℙ n) (Z n) (hZ n) (htight n)) atTop
        (@nhds (TightProbMeasure X) (couplingSequentialTopology X)
          (tightLaw ℙ₀ Z₀ hZ₀ htight₀)) := by
  rw [tendsto_couplingSequentialTopology_iff hsub]
  refine forall₂_congr fun φ _ ↦ exists_congr fun ψ ↦ and_congr_right fun _ ↦ ?_
  exact convergesInLawViaCoupling_iff_convergesViaCoupling
    (fun k ↦ ℙ (φ (ψ k))) ℙ₀ (fun k ↦ Z (φ (ψ k))) Z₀
    (fun k ↦ hZ (φ (ψ k))) hZ₀ (fun k ↦ htight (φ (ψ k))) htight₀

private lemma isTight_map_limit_of_tendstoAEInCompacts {X Ω : Type*} [TopologicalSpace X]
    [T2Space X] [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {Y : ℕ → Ω → X} {Y₀ : Ω → X} (hY₀ : @Measurable Ω X mΩ (borel X) Y₀)
    (hconv : TendstoAEInCompacts ℙ Y Y₀) :
    @IsTightMeasureSet X (borel X) _ {@Measure.map Ω X mΩ (borel X) Y₀ ℙ} := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  rw [isTightMeasureSet_singleton_iff_ofReal]
  intro ε hε
  obtain ⟨K, hKc, hK_prob⟩ := hconv.strong_tightness hε
  refine ⟨K, hKc, ?_⟩
  rw [Measure.map_apply hY₀ hKc.isClosed.measurableSet.compl, Set.preimage_compl]
  have hsub_ev : {ω : Ω | ∀ n : ℕ, Y n ω ∈ K} ⊆
      (Y₀ ⁻¹' K) ∪ {ω : Ω | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω))} := by
    intro ω hω
    by_cases hlim : Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω))
    · exact Or.inl (hKc.isClosed.mem_of_tendsto hlim (Eventually.of_forall hω))
    · exact Or.inr hlim
  have hnull : ℙ {ω : Ω | ¬ Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω))} = 0 :=
    ae_iff.mp hconv.ae_tendsto
  have hK_le : ENNReal.ofReal (1 - ε) < ℙ (Y₀ ⁻¹' K) :=
    hK_prob.trans_le ((measure_mono hsub_ev).trans ((measure_union_le _ _).trans_eq
      (by rw [hnull, add_zero])))
  rw [measure_compl (hY₀ hKc.isClosed.measurableSet) (measure_ne_top ℙ _), measure_univ]
  refine (tsub_le_tsub_left hK_le.le 1).trans ?_
  by_cases hε1 : 1 ≤ ε
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith), tsub_zero, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hε1
  · push Not at hε1
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - ε)]
    ring_nf; exact le_rfl

private lemma map_unitInterval_limit_eq {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) {μ : ℕ → TightProbMeasure X} {μ₀ : TightProbMeasure X}
    (hconv : ConvergesViaCoupling μ μ₀)
    {α : ℕ → ℕ} (hα : StrictMono α)
    {Y : ℕ → unitInterval → X} {Y₀ : unitInterval → X}
    (hY : ∀ l, @Measurable unitInterval X _ (borel X) (Y l))
    (hY₀ : @Measurable unitInterval X _ (borel X) Y₀)
    (hmap : ∀ l, @Measure.map unitInterval X _ (borel X) (Y l) (volume : Measure unitInterval) =
      (μ (α l)).toMeasure)
    (hconv_ae : TendstoAEInCompacts (volume : Measure unitInterval) Y Y₀) :
    @Measure.map unitInterval X _ (borel X) Y₀ (volume : Measure unitInterval) =
      μ₀.toMeasure := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : IsProbabilityMeasure μ₀.toMeasure := μ₀.isProbabilityMeasure
  have _ : IsProbabilityMeasure
      (@Measure.map unitInterval X _ (borel X) Y₀ (volume : Measure unitInterval)) :=
    (Measure.isProbabilityMeasure_map_iff hY₀.aemeasurable).mpr inferInstance
  refine (measure_eq_of_isTight_forall_integral_eq hsub μ₀.toMeasure _ μ₀.isTight
    fun f ↦ ?_).symm
  have hlim_μ₀ := convergesViaCoupling_imp_tendsto_integral
    (convergesViaCoupling_subseq hα.tendsto_atTop hconv) f
  have hf_int : ∀ l, ∫ x, f x ∂(μ (α l)).toMeasure =
      ∫ ω, f (Y l ω) ∂(volume : Measure unitInterval) := fun l ↦ by
    rw [← hmap l, MeasureTheory.integral_map (hY l).aemeasurable
      f.continuous.aestronglyMeasurable]
  have hf_inf : ∫ x, f x ∂(Measure.map Y₀ (volume : Measure unitInterval)) =
      ∫ ω, f (Y₀ ω) ∂(volume : Measure unitInterval) :=
    MeasureTheory.integral_map hY₀.aemeasurable f.continuous.aestronglyMeasurable
  have hlim_Y₀ : Tendsto (fun l ↦ ∫ x, f x ∂(μ (α l)).toMeasure) atTop
      (𝓝 (∫ x, f x ∂(Measure.map Y₀ (volume : Measure unitInterval)))) := by
    simp_rw [hf_int, hf_inf]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun l ↦ (f.continuous.measurable.comp (hY l)).aestronglyMeasurable)
      (MeasureTheory.integrable_const ‖f‖)
      (fun l ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (Y l ω)) ?_
    filter_upwards [hconv_ae.ae_tendsto] with ω hω
    exact f.continuous.continuousAt.tendsto.comp hω
  exact tendsto_nhds_unique hlim_μ₀ hlim_Y₀

/-- In a submetric space, a posteriori convergence in law is equivalent to every subsequence
admitting a further subsequence with a Skorokhod representation on `(unitInterval, volume)`
converging almost surely in compacts to a copy of `Z₀`. -/
theorem convergesInLawAPosteriori_iff_unitInterval
    {X : Type u} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] (ℙ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ℙ n)]
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] (ℙ₀ : Measure Ω₀) [IsProbabilityMeasure ℙ₀]
    (Z : ∀ n, Ω n → X) (Z₀ : Ω₀ → X)
    (hZ : ∀ n, @Measurable (Ω n) X (mΩ n) (borel X) (Z n))
    (hZ₀ : @Measurable Ω₀ X mΩ₀ (borel X) Z₀)
    (htight : ∀ n, @IsTightMeasureSet X (borel X) _
      {@Measure.map (Ω n) X (mΩ n) (borel X) (Z n) (ℙ n)})
    (htight₀ : @IsTightMeasureSet X (borel X) _
      {@Measure.map Ω₀ X mΩ₀ (borel X) Z₀ ℙ₀}) :
    ConvergesInLawAPosteriori ℙ ℙ₀ Z Z₀ ↔
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∃ (Y : ℕ → unitInterval → X) (Y₀ : unitInterval → X),
            (∀ k, @Measurable unitInterval X _ (borel X) (Y k)) ∧
            @Measurable unitInterval X _ (borel X) Y₀ ∧
            (∀ k, @Measure.map unitInterval X _ (borel X) (Y k)
              (volume : Measure unitInterval) =
                @Measure.map (Ω (φ (ψ k))) X (mΩ (φ (ψ k))) (borel X) (Z (φ (ψ k)))
                  (ℙ (φ (ψ k)))) ∧
            @Measure.map unitInterval X _ (borel X) Y₀ (volume : Measure unitInterval) =
              @Measure.map Ω₀ X mΩ₀ (borel X) Z₀ ℙ₀ ∧
            TendstoAEInCompacts (volume : Measure unitInterval) Y Y₀ := by
  let μ : ℕ → TightProbMeasure X := fun n ↦ tightLaw (ℙ n) (Z n) (hZ n) (htight n)
  let μ₀ : TightProbMeasure X := tightLaw ℙ₀ Z₀ hZ₀ htight₀
  constructor
  · intro hpost φ hφ
    obtain ⟨ψ₁, hψ₁, hconv₁⟩ := hpost φ hφ
    rw [convergesInLawViaCoupling_iff_convergesViaCoupling _ ℙ₀ _ Z₀
      (fun k ↦ hZ (φ (ψ₁ k))) hZ₀ (fun k ↦ htight (φ (ψ₁ k))) htight₀] at hconv₁
    have htight_sub : @IsTightMeasureSet X (borel X) _
        (Set.range fun k ↦ (μ (φ (ψ₁ k))).toMeasure) :=
      convergesViaCoupling_imp_uniformly_tauTight hsub hconv₁
    let _ : MeasurableSpace X := borel X
    have _ : BorelSpace X := ⟨rfl⟩
    obtain ⟨α, Y, Y₀, hα_mono, hY, hY₀, hmap, hconv_ae⟩ :=
      exists_subseq_ae_skorokhod_of_uniformly_tauTight hsub
        (fun k ↦ (μ (φ (ψ₁ k))).toMeasure)
        (fun k ↦ (μ (φ (ψ₁ k))).isProbabilityMeasure) htight_sub id
    have hmap₀ := map_unitInterval_limit_eq hsub hconv₁ hα_mono hY hY₀ hmap hconv_ae
    refine ⟨ψ₁ ∘ α, hψ₁.comp hα_mono, Y, Y₀, hY, hY₀, fun l ↦ ?_, ?_, hconv_ae⟩
    · simpa [μ, tightLaw_toMeasure] using hmap l
    · simpa [μ₀, tightLaw_toMeasure] using hmap₀
  · intro hunit φ hφ
    obtain ⟨ψ, hψ, Y, Y₀, hY, hY₀, hmap, hmap₀, hconv_ae⟩ := hunit φ hφ
    refine ⟨ψ, hψ, ?_⟩
    rw [convergesInLawViaCoupling_iff_convergesViaCoupling _ ℙ₀ _ Z₀
      (fun k ↦ hZ (φ (ψ k))) hZ₀ (fun k ↦ htight (φ (ψ k))) htight₀]
    exact convergesViaCoupling_of_unitInterval Y Y₀ hY hY₀
      (fun k ↦ (hmap k).trans (tightLaw_toMeasure _ _ _ _).symm)
      (hmap₀.trans (tightLaw_toMeasure _ _ _ _).symm) hconv_ae

/-- Convenience common-probability-space version of `ConvergesInLawViaCoupling`. -/
def ConvergesInLawViaCouplingOn {X : Type u} [TopologicalSpace X]
    {Ω : Type v} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Z : ℕ → Ω → X) (Z₀ : Ω → X) : Prop :=
  ConvergesInLawViaCoupling (fun _ ↦ ℙ) ℙ Z Z₀

/-- Unfolding characterization of `ConvergesInLawViaCouplingOn`. -/
@[simp]
theorem convergesInLawViaCouplingOn_iff {X : Type u} [TopologicalSpace X]
    {Ω : Type v} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Z : ℕ → Ω → X) (Z₀ : Ω → X) :
    ConvergesInLawViaCouplingOn ℙ Z Z₀ ↔
      ConvergesInLawViaCoupling (fun _ ↦ ℙ) ℙ Z Z₀ :=
  Iff.rfl

/-- Convenience common-probability-space version of `ConvergesInLawAPosteriori`. -/
def ConvergesInLawAPosterioriOn {X : Type u} [TopologicalSpace X]
    {Ω : Type v} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Z : ℕ → Ω → X) (Z₀ : Ω → X) : Prop :=
  ConvergesInLawAPosteriori (fun _ ↦ ℙ) ℙ Z Z₀

/-- Unfolding characterization of `ConvergesInLawAPosterioriOn`. -/
@[simp]
theorem convergesInLawAPosterioriOn_iff {X : Type u} [TopologicalSpace X]
    {Ω : Type v} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (Z : ℕ → Ω → X) (Z₀ : Ω → X) :
    ConvergesInLawAPosterioriOn ℙ Z Z₀ ↔
      ConvergesInLawAPosteriori (fun _ ↦ ℙ) ℙ Z Z₀ :=
  Iff.rfl

/-- In a submetric space, almost sure convergence in compacts on a common probability space
implies `ConvergesInLawViaCouplingOn` (and hence `ConvergesInLawAPosterioriOn`). -/
theorem convergesInLawViaCouplingOn_of_tendstoAEInCompacts {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) {Ω : Type v} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {Z : ℕ → Ω → X} {Z₀ : Ω → X}
    (hZ : ∀ n, @Measurable Ω X mΩ (borel X) (Z n))
    (hZ₀ : @Measurable Ω X mΩ (borel X) Z₀)
    (hconv : TendstoAEInCompacts ℙ Z Z₀) :
    ConvergesInLawViaCouplingOn ℙ Z Z₀ := by
  have ht2 : T2Space X := hsub.t2Space
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have htight_range : IsTightMeasureSet (Set.range fun n ↦ ℙ.map (Z n)) :=
    isTightMeasureSet_range_map_of_isStronglyTight hZ hconv.isStronglyTight
  have htight : ∀ n, IsTightMeasureSet {ℙ.map (Z n)} := fun n ↦
    htight_range.subset (singleton_subset_iff.mpr ⟨n, rfl⟩)
  have htight₀ := isTight_map_limit_of_tendstoAEInCompacts ℙ hZ₀ hconv
  exact convergesInLawViaCoupling_of_coupling hsub (fun _ ↦ ℙ) ℙ hZ hZ₀ htight htight₀
    ℙ Z Z₀ hZ hZ₀ (fun _ ↦ rfl) rfl hconv

/-- Common-probability-space form of
`convergesInLawAPosteriori_iff_tendsto_couplingSequentialTopology`. -/
theorem convergesInLawAPosterioriOn_iff_tendsto_couplingSequentialTopology
    {X : Type u} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Z : ℕ → Ω → X) (Z₀ : Ω → X)
    (hZ : ∀ n, @Measurable Ω X mΩ (borel X) (Z n))
    (hZ₀ : @Measurable Ω X mΩ (borel X) Z₀)
    (htight : ∀ n, @IsTightMeasureSet X (borel X) _
      {@Measure.map Ω X mΩ (borel X) (Z n) ℙ})
    (htight₀ : @IsTightMeasureSet X (borel X) _
      {@Measure.map Ω X mΩ (borel X) Z₀ ℙ}) :
    ConvergesInLawAPosterioriOn ℙ Z Z₀ ↔
      Tendsto (fun n ↦ tightLaw ℙ (Z n) (hZ n) (htight n)) atTop
        (@nhds (TightProbMeasure X) (couplingSequentialTopology X)
          (tightLaw ℙ Z₀ hZ₀ htight₀)) :=
  convergesInLawAPosteriori_iff_tendsto_couplingSequentialTopology hsub (fun _ ↦ ℙ) ℙ Z Z₀
    hZ hZ₀ htight htight₀

private lemma thinMeasure_eq_of_eq_on_isCompact' {X : Type*} [τ : TopologicalSpace X] [T2Space X]
    {μ ν : @MeasureTheory.Measure X (thinMeasurableSpace X)}
    (hμ : @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) μ)
    (hν : @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X) ν)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) τ {μ})
    (h_agree : ∀ K : Set X, IsCompact K → μ K = ν K) : μ = ν := by
  let _ : MeasurableSpace X := thinMeasurableSpace X
  have _ := hμ; have _ := hν
  have hex : ∀ n : ℕ, ∃ C : Set X, IsCompact C ∧ μ Cᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n ↦ (isTightMeasureSet_singleton_iff_ofReal μ).1 htight
      (1 / ((n : ℝ) + 1)) (by positivity)
  choose C hCc hCμ using hex
  let K : ℕ → Set X := Set.accumulate C
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ by
    change IsCompact (Set.accumulate C n)
    rw [Set.accumulate_def]
    exact (Set.finite_le_nat n).isCompact_biUnion fun i _ ↦ hCc i
  have hKmono : Monotone K := Set.monotone_accumulate
  have hKcompl : ∀ n, μ (K n)ᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
    (measure_mono (compl_subset_compl.2 (Set.subset_accumulate (x := n)))).trans (hCμ n)
  let Kinf : Set X := ⋃ n, K n
  have hK_thin : ∀ n, MeasurableSet (K n) := fun n ↦ measurableSet_thin_of_isCompact (hKc n)
  have htend_zero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hKinf_compl : ∀ (ρ : Measure X), (∀ n, ρ (K n)ᶜ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))) →
      ρ Kinfᶜ = 0 := fun ρ hρ ↦ le_antisymm
    (ge_of_tendsto' htend_zero fun n ↦
      (measure_mono (compl_subset_compl.2 (subset_iUnion K n))).trans (hρ n)) zero_le
  have hKinf_compl_μ : μ Kinfᶜ = 0 := hKinf_compl μ hKcompl
  have hKinf_compl_ν : ν Kinfᶜ = 0 := hKinf_compl ν fun n ↦ by
    have hνc : ν (K n)ᶜ = μ (K n)ᶜ := by
      rw [measure_compl (hK_thin n) (measure_ne_top ν _),
        measure_compl (hK_thin n) (measure_ne_top μ _),
        measure_univ, measure_univ, h_agree (K n) (hKc n)]
    exact hνc ▸ hKcompl n
  have h_inter_K : ∀ n : ℕ, ∀ A : Set X, MeasurableSet A → μ (A ∩ K n) = ν (A ∩ K n) := by
    intro n A hA
    induction A, hA using MeasurableSpace.induction_on_inter
      (s := {K : Set X | IsCompact K}) (thinMeasurableSpace_def X)
      (fun _ h1 _ h2 _ ↦ h1.inter h2) with
    | empty => simp
    | basic C hC => exact h_agree (C ∩ K n) (hC.inter (hKc n))
    | compl A hA ih =>
      have hdiff : Aᶜ ∩ K n = K n \ (A ∩ K n) := by ext x; simp; tauto
      rw [hdiff, measure_sdiff inter_subset_right (hA.inter (hK_thin n)).nullMeasurableSet
          (measure_ne_top μ _),
        measure_sdiff inter_subset_right (hA.inter (hK_thin n)).nullMeasurableSet
          (measure_ne_top ν _),
        h_agree (K n) (hKc n), ih]
    | iUnion f hdisj hf ih =>
      have hd : Pairwise (Disjoint on fun i ↦ f i ∩ K n) :=
        hdisj.mono fun _ _ h ↦ h.mono inter_subset_left inter_subset_left
      rw [Set.iUnion_inter, measure_iUnion hd (fun i ↦ (hf i).inter (hK_thin n)),
        measure_iUnion hd (fun i ↦ (hf i).inter (hK_thin n))]
      exact tsum_congr ih
  refine Measure.ext fun A hA ↦ ?_
  have hKinf_thin : MeasurableSet Kinf := MeasurableSet.iUnion hK_thin
  have hsplit : ∀ (ρ : Measure X), ρ Kinfᶜ = 0 → ρ A = ρ (A ∩ Kinf) := fun ρ h0 ↦ by
    have hdiff : ρ (A \ Kinf) = 0 := measure_mono_null (fun _ hx ↦ hx.2) h0
    have hu := measure_union (μ := ρ) disjoint_inf_sdiff (hA.diff hKinf_thin)
    rwa [inter_union_sdiff, hdiff, add_zero] at hu
  have hmono_A : Monotone (fun n ↦ A ∩ K n) := fun _ _ h ↦ inter_subset_inter_right A (hKmono h)
  rw [hsplit μ hKinf_compl_μ, hsplit ν hKinf_compl_ν, Set.inter_iUnion,
    hmono_A.measure_iUnion, hmono_A.measure_iUnion]
  exact iSup_congr fun n ↦ h_inter_K n A hA

private lemma submetric_map_prob {X : Type*} [TopologicalSpace X] {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {Z : Ω → X} (hZ : SubmetricRandomElement Z) :
    @MeasureTheory.IsProbabilityMeasure X (thinMeasurableSpace X)
      (@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ) := by
  let _ : MeasurableSpace X := thinMeasurableSpace X
  have hZm : Measurable Z := (submetricRandomElement_iff Z).mp hZ
  exact (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).mpr inferInstance

/-- Canonical `TightProbMeasure X` law of a `SubmetricRandomElement Z : Ω → X` whose
`thinMeasurableSpace X` pushforward is `τ`-tight, obtained as its unique `τ`-Radon Borel
extension via `exists_unique_tauRegular_tauRadon_extension`. -/
def submetricLaw {X : Type u} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Z : Ω → X) (hZ : SubmetricRandomElement Z)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ}) :
    TightProbMeasure X :=
  let hex := exists_unique_tauRegular_tauRadon_extension hsub
    (@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ) (submetric_map_prob ℙ hZ) htight
  ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.2.1⟩

/-- Defining property of `submetricLaw`: its Borel measure agrees with the `thinMeasurableSpace X`
pushforward law of `Z` on every compact subset `K`. -/
theorem submetricLaw_apply_isCompact {X : Type u} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Z : Ω → X) (hZ : SubmetricRandomElement Z)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ})
    {K : Set X} (hK : IsCompact K) :
    (submetricLaw hsub ℙ Z hZ htight).toMeasure K =
      (@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ) K := by
  unfold submetricLaw
  exact (exists_unique_tauRegular_tauRadon_extension hsub
    (@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ)
    (submetric_map_prob ℙ hZ) htight).choose_spec.2.1 K hK

/-- `submetricLaw` is `τ`-Radon (`Measure.InnerRegular`). -/
theorem submetricLaw_innerRegular {X : Type u} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Z : Ω → X) (hZ : SubmetricRandomElement Z)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ}) :
    @MeasureTheory.Measure.InnerRegular X (borel X) _
      (submetricLaw hsub ℙ Z hZ htight).toMeasure := by
  unfold submetricLaw
  exact (exists_unique_tauRegular_tauRadon_extension hsub
    (@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ)
    (submetric_map_prob ℙ hZ) htight).choose_spec.2.2.2.2.1

/-- Uniqueness of `submetricLaw`: any `TightProbMeasure X` agreeing with the `thinMeasurableSpace`
pushforward law of `Z` on all compact sets equals `submetricLaw`. -/
theorem submetricLaw_eq_of_isCompact {X : Type u} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Z : Ω → X) (hZ : SubmetricRandomElement Z)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ})
    {μ : TightProbMeasure X}
    (hagree : ∀ K : Set X, IsCompact K →
      μ.toMeasure K = (@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ) K) :
    μ = submetricLaw hsub ℙ Z hZ htight := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : IsProbabilityMeasure μ.toMeasure := μ.isProbabilityMeasure
  have _ : IsFiniteMeasure μ.toMeasure := inferInstance
  have hrad := innerRegular_of_isTight hsub μ.toMeasure μ.isTight
  ext1
  unfold submetricLaw
  exact (exists_unique_tauRegular_tauRadon_extension hsub
    (@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ)
    (submetric_map_prob ℙ hZ) htight).choose_spec.2.2.2.2.2.2
    μ.toMeasure μ.isProbabilityMeasure hrad hagree

/-- When a `SubmetricRandomElement Z` is Borel measurable with `τ`-tight Borel pushforward, its
canonical `submetricLaw` coincides with `tightLaw`. -/
theorem submetricLaw_eq_tightLaw {X : Type u} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Z : Ω → X) (hZ : SubmetricRandomElement Z)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ})
    (hZb : @Measurable Ω X mΩ (borel X) Z)
    (htightb : @IsTightMeasureSet X (borel X) _ {@Measure.map Ω X mΩ (borel X) Z ℙ}) :
    submetricLaw hsub ℙ Z hZ htight = tightLaw ℙ Z hZb htightb := by
  have _ : T2Space X := hsub.t2Space
  refine (submetricLaw_eq_of_isCompact hsub ℙ Z hZ htight fun K hKc ↦ ?_).symm
  rw [tightLaw_toMeasure]
  have hK_thin : MeasurableSet[thinMeasurableSpace X] K := measurableSet_thin_of_isCompact hKc
  have hK_borel : MeasurableSet[borel X] K := thinMeasurableSpace_le_borel K hK_thin
  have hZ_thin : @Measurable Ω X mΩ (thinMeasurableSpace X) Z :=
    (submetricRandomElement_iff Z).mp hZ
  rw [@Measure.map_apply Ω X mΩ (borel X) ℙ Z hZb K hK_borel,
    @Measure.map_apply Ω X mΩ (thinMeasurableSpace X) ℙ Z hZ_thin K hK_thin]

private lemma map_thin_eq_of_borel_eq_submetricLaw {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Z : Ω → X) (hZ : SubmetricRandomElement Z)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ})
    {Y : unitInterval → X} (hY : @Measurable unitInterval X _ (borel X) Y)
    (hY_thin : SubmetricRandomElement Y)
    (hmap_borel : @Measure.map unitInterval X _ (borel X) Y (volume : Measure unitInterval) =
      (submetricLaw hsub ℙ Z hZ htight).toMeasure) :
    @Measure.map unitInterval X _ (thinMeasurableSpace X) Y (volume : Measure unitInterval) =
      @Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ := by
  have _ : T2Space X := hsub.t2Space
  refine (thinMeasure_eq_of_eq_on_isCompact' (submetric_map_prob ℙ hZ)
    (submetric_map_prob _ hY_thin) htight fun K hKc ↦ ?_).symm
  have hK_thin : MeasurableSet[thinMeasurableSpace X] K := measurableSet_thin_of_isCompact hKc
  have hK_borel : MeasurableSet[borel X] K := thinMeasurableSpace_le_borel K hK_thin
  rw [@Measure.map_apply unitInterval X _ (thinMeasurableSpace X)
      (volume : Measure unitInterval) Y ((submetricRandomElement_iff Y).mp hY_thin) K hK_thin,
    ← @Measure.map_apply unitInterval X _ (borel X) (volume : Measure unitInterval)
      Y hY K hK_borel, hmap_borel]
  exact (submetricLaw_apply_isCompact hsub ℙ Z hZ htight hKc).symm

private lemma completion_apply_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set (NullMeasurableSpace α μ)) :
    μ.completion s = μ s :=
  Measure.completion_apply μ s

private lemma measurable_completion_of_unitInterval {X : Type*} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) (Y : unitInterval → X) (hY : SubmetricRandomElement Y)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map unitInterval X _ (thinMeasurableSpace X) Y (volume : Measure unitInterval)}) :
    @Measurable (NullMeasurableSpace unitInterval (volume : Measure unitInterval)) X _ (borel X)
      (Y : NullMeasurableSpace unitInterval (volume : Measure unitInterval) → X) :=
  submetricRandomElement_measurable_completion_borel
    (volume : Measure unitInterval) hsub Y hY htight

private lemma completion_tendstoAEInCompacts {X : Type*} [TopologicalSpace X]
    {Y : ℕ → unitInterval → X} {Y₀ : unitInterval → X}
    (hconv : TendstoAEInCompacts (volume : Measure unitInterval) Y Y₀) :
    TendstoAEInCompacts (volume : Measure unitInterval).completion
      (Y : ℕ → NullMeasurableSpace unitInterval (volume : Measure unitInterval) → X) Y₀ := by
  let Yc : ℕ → NullMeasurableSpace unitInterval (volume : Measure unitInterval) → X := Y
  let Y₀c : NullMeasurableSpace unitInterval (volume : Measure unitInterval) → X := Y₀
  change TendstoAEInCompacts (volume : Measure unitInterval).completion Yc Y₀c
  rw [tendstoAEInCompacts_iff]
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · rw [ae_iff, completion_apply_eq]
    exact ae_iff.mp hconv.ae_tendsto
  · obtain ⟨K, hKc, hK_prob⟩ := hconv.strong_tightness hε
    refine ⟨K, hKc, ?_⟩
    rwa [completion_apply_eq]

private lemma map_completion_eq_submetricLaw {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (Z : Ω → X) (hZ : SubmetricRandomElement Z)
    (htight : @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ})
    {Y : unitInterval → X} (hY : SubmetricRandomElement Y)
    (hYc : @Measurable (NullMeasurableSpace unitInterval (volume : Measure unitInterval)) X _
      (borel X) Y)
    (hmap_thin : @Measure.map unitInterval X _ (thinMeasurableSpace X) Y
      (volume : Measure unitInterval) =
      @Measure.map Ω X mΩ (thinMeasurableSpace X) Z ℙ)
    (hprob_c : IsProbabilityMeasure (volume : Measure unitInterval).completion)
    (hY_tight_borel : @IsTightMeasureSet X (borel X) _
      {@Measure.map (NullMeasurableSpace unitInterval (volume : Measure unitInterval)) X _
        (borel X) Y (volume : Measure unitInterval).completion}) :
    @Measure.map (NullMeasurableSpace unitInterval (volume : Measure unitInterval)) X _
      (borel X) Y (volume : Measure unitInterval).completion =
      (submetricLaw hsub ℙ Z hZ htight).toMeasure := by
  have _ : T2Space X := hsub.t2Space
  let Yc : NullMeasurableSpace unitInterval (volume : Measure unitInterval) → X := Y
  have hν_eq : tightLaw (volume : Measure unitInterval).completion Yc hYc hY_tight_borel =
      submetricLaw hsub ℙ Z hZ htight := by
    refine submetricLaw_eq_of_isCompact hsub ℙ Z hZ htight fun K hKc ↦ ?_
    have hK_thin : MeasurableSet[thinMeasurableSpace X] K := measurableSet_thin_of_isCompact hKc
    have hK_borel : MeasurableSet[borel X] K := thinMeasurableSpace_le_borel K hK_thin
    rw [tightLaw_toMeasure_apply,
      @Measure.map_apply (NullMeasurableSpace unitInterval (volume : Measure unitInterval)) X _
        (borel X) (volume : Measure unitInterval).completion Yc hYc K hK_borel,
      completion_apply_eq (volume : Measure unitInterval) (Yc ⁻¹' K)]
    change (volume : Measure unitInterval) (Y ⁻¹' K) = _
    rw [← @Measure.map_apply unitInterval X _ (thinMeasurableSpace X)
        (volume : Measure unitInterval) Y ((submetricRandomElement_iff Y).mp hY) K hK_thin,
      hmap_thin]
  exact (tightLaw_toMeasure _ _ _ _).symm.trans (congrArg TightProbMeasure.toMeasure hν_eq)

/-- Link between `couplingSequentialTopology X` convergence of `submetricLaw`s and existence of
`unitInterval` Skorokhod representations by `SubmetricRandomElement`s. -/
theorem submetricRandomElement_tendsto_couplingSequentialTopology_iff
    {X : Type u} [TopologicalSpace X] (hsub : IsSubmetricSpace X)
    {Ω : ℕ → Type v} [mΩ : ∀ n, MeasurableSpace (Ω n)] (ℙ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ℙ n)]
    {Ω₀ : Type w} [mΩ₀ : MeasurableSpace Ω₀] (ℙ₀ : Measure Ω₀) [IsProbabilityMeasure ℙ₀]
    (Z : ∀ n, Ω n → X) (Z₀ : Ω₀ → X)
    (hZ : ∀ n, SubmetricRandomElement (Z n)) (hZ₀ : SubmetricRandomElement Z₀)
    (htight : ∀ n, @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map (Ω n) X (mΩ n) (thinMeasurableSpace X) (Z n) (ℙ n)})
    (htight₀ : @IsTightMeasureSet X (thinMeasurableSpace X) _
      {@Measure.map Ω₀ X mΩ₀ (thinMeasurableSpace X) Z₀ ℙ₀}) :
    Tendsto (fun n ↦ submetricLaw hsub (ℙ n) (Z n) (hZ n) (htight n)) atTop
        (@nhds (TightProbMeasure X) (couplingSequentialTopology X)
          (submetricLaw hsub ℙ₀ Z₀ hZ₀ htight₀)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          ∃ (Y : ℕ → unitInterval → X) (Y₀ : unitInterval → X),
            (∀ k, SubmetricRandomElement (Y k)) ∧
            SubmetricRandomElement Y₀ ∧
            (∀ k, @Measure.map unitInterval X _ (thinMeasurableSpace X) (Y k)
              (volume : Measure unitInterval) =
                @Measure.map (Ω (φ (ψ k))) X (mΩ (φ (ψ k))) (thinMeasurableSpace X)
                  (Z (φ (ψ k))) (ℙ (φ (ψ k)))) ∧
            @Measure.map unitInterval X _ (thinMeasurableSpace X) Y₀
              (volume : Measure unitInterval) =
                @Measure.map Ω₀ X mΩ₀ (thinMeasurableSpace X) Z₀ ℙ₀ ∧
            TendstoAEInCompacts (volume : Measure unitInterval) Y Y₀ := by
  have ht2 : T2Space X := hsub.t2Space
  let μ : ℕ → TightProbMeasure X := fun n ↦ submetricLaw hsub (ℙ n) (Z n) (hZ n) (htight n)
  let μ₀ : TightProbMeasure X := submetricLaw hsub ℙ₀ Z₀ hZ₀ htight₀
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  constructor
  · intro htend φ hφ
    obtain ⟨ψ₁, hψ₁, hconv₁⟩ :=
      (tendsto_couplingSequentialTopology_iff hsub μ μ₀).mp htend φ hφ
    have htight_sub : @IsTightMeasureSet X (borel X) _
        (Set.range fun k ↦ (μ (φ (ψ₁ k))).toMeasure) :=
      convergesViaCoupling_imp_uniformly_tauTight hsub hconv₁
    obtain ⟨α, Y, Y₀, hα_mono, hY, hY₀, hmap, hconv_ae⟩ :=
      exists_subseq_ae_skorokhod_of_uniformly_tauTight hsub
        (fun k ↦ (μ (φ (ψ₁ k))).toMeasure)
        (fun k ↦ (μ (φ (ψ₁ k))).isProbabilityMeasure) htight_sub id
    have hY_thin : ∀ l, SubmetricRandomElement (Y l) := fun l ↦
      (submetricRandomElement_iff (Y l)).mpr ((hY l).mono le_rfl thinMeasurableSpace_le_borel)
    have hY₀_thin : SubmetricRandomElement Y₀ :=
      (submetricRandomElement_iff Y₀).mpr (hY₀.mono le_rfl thinMeasurableSpace_le_borel)
    have hmap₀_borel := map_unitInterval_limit_eq hsub hconv₁ hα_mono hY hY₀ hmap hconv_ae
    refine ⟨ψ₁ ∘ α, hψ₁.comp hα_mono, Y, Y₀, hY_thin, hY₀_thin, fun l ↦ ?_, ?_, hconv_ae⟩
    · exact map_thin_eq_of_borel_eq_submetricLaw hsub _ (Z _) (hZ _) (htight _) (hY l)
        (hY_thin l) (hmap l)
    · exact map_thin_eq_of_borel_eq_submetricLaw hsub ℙ₀ Z₀ hZ₀ htight₀ hY₀ hY₀_thin hmap₀_borel
  · intro hunit
    rw [tendsto_couplingSequentialTopology_iff hsub]
    intro φ hφ
    obtain ⟨ψ, hψ, Y, Y₀, hY, hY₀, hmap_thin, hmap₀_thin, hconv_ae⟩ := hunit φ hφ
    let Ωc := NullMeasurableSpace unitInterval (volume : Measure unitInterval)
    let Yc : ℕ → Ωc → X := Y
    let Y₀c : Ωc → X := Y₀
    have hℙc : IsProbabilityMeasure (volume : Measure unitInterval).completion :=
      ⟨(completion_apply_eq _ univ).trans measure_univ⟩
    have hYc_meas : ∀ k, Measurable (Yc k) := fun k ↦ measurable_completion_of_unitInterval
      hsub (Y k) (hY k) (by rw [hmap_thin k]; exact htight _)
    have hY₀c_meas : Measurable Y₀c :=
      measurable_completion_of_unitInterval hsub Y₀ hY₀ (by rw [hmap₀_thin]; exact htight₀)
    have hconv_c : TendstoAEInCompacts (volume : Measure unitInterval).completion Yc Y₀c :=
      completion_tendstoAEInCompacts hconv_ae
    have hY_range_tight :=
      isTightMeasureSet_range_map_of_isStronglyTight hYc_meas hconv_c.isStronglyTight
    have hY_tight_borel : ∀ k,
        IsTightMeasureSet {(volume : Measure unitInterval).completion.map (Yc k)} :=
      fun k ↦ hY_range_tight.subset (singleton_subset_iff.mpr ⟨k, rfl⟩)
    have hY₀_tight_borel := isTight_map_limit_of_tendstoAEInCompacts
      (volume : Measure unitInterval).completion hY₀c_meas hconv_c
    have hmap_eq : ∀ k,
        (volume : Measure unitInterval).completion.map (Yc k) = (μ (φ (ψ k))).toMeasure :=
      fun k ↦ map_completion_eq_submetricLaw hsub (ℙ (φ (ψ k))) (Z _) (hZ _) (htight _)
        (hY k) (hYc_meas k) (hmap_thin k) hℙc (hY_tight_borel k)
    have hmap₀_eq : (volume : Measure unitInterval).completion.map Y₀c = μ₀.toMeasure :=
      map_completion_eq_submetricLaw hsub ℙ₀ Z₀ hZ₀ htight₀ hY₀ hY₀c_meas hmap₀_thin hℙc
        hY₀_tight_borel
    exact ⟨ψ, hψ, convergesViaCoupling_of_coupling hsub
      (volume : Measure unitInterval).completion Yc Y₀c hYc_meas hY₀c_meas
      hmap_eq hmap₀_eq hconv_c⟩

/-! ### Strong tightness and relative compactness on `(H, τ_w)` -/

/-- In any real Hilbert space `H` (not necessarily separable), an almost surely weakly convergent
sequence `Y n → Y_inf` in `WeakSpace ℝ H` is strongly `τ_w`-tight (by uniform boundedness of
weakly convergent sequences and weak compactness of norm-closed balls). -/
theorem isStronglyTight_of_tendsto_ae_weakSpace {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {Y : ℕ → Ω → WeakSpace ℝ H} {Y_inf : Ω → WeakSpace ℝ H}
    (hae : ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))) :
    IsStronglyTight ℙ Y := by
  rw [isStronglyTight_iff]
  intro ε hε
  let K : ℕ → Set (WeakSpace ℝ H) := fun m ↦ toWeakSpace ℝ H '' Metric.closedBall (0 : H) (m : ℝ)
  let A : ℕ → Set Ω := fun m ↦ {ω : Ω | ∀ n : ℕ, Y n ω ∈ K m}
  have hA_mono : Monotone A := fun m₁ m₂ hm ω hω n ↦ by
    obtain ⟨y, hy, hyn⟩ := hω n
    exact ⟨y, Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm) hy, hyn⟩
  have hE_sub : {ω : Ω | Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))} ⊆ ⋃ m : ℕ, A m := by
    intro ω hω
    let u : ℕ → H := fun n ↦ (toWeakSpace ℝ H).symm (Y n ω)
    have hu_lim : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop
        (𝓝 (toWeakSpace ℝ H ((toWeakSpace ℝ H).symm (Y_inf ω)))) := by simpa [u] using hω
    obtain ⟨C, hC⟩ := hu_lim.isBounded_range_of_toWeakSpace.subset_closedBall 0
    obtain ⟨m, hm⟩ := exists_nat_ge C
    exact mem_iUnion.mpr ⟨m, fun n ↦
      ⟨u n, Metric.closedBall_subset_closedBall hm (hC (mem_range_self n)), by simp [u]⟩⟩
  have hUnion_one : ℙ (⋃ m : ℕ, A m) = 1 := by
    refine le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) ?_
    have hnull : ℙ (⋃ m : ℕ, A m)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hE_sub) (ae_iff.mp hae)
    have h1 : (1 : ℝ≥0∞) ≤ ℙ (⋃ m : ℕ, A m) + ℙ (⋃ m : ℕ, A m)ᶜ := by
      rw [← measure_univ (μ := ℙ)]
      exact (measure_mono (Set.union_compl_self _).symm.subset).trans (measure_union_le _ _)
    rwa [hnull, add_zero] at h1
  have hlt : ENNReal.ofReal (1 - ε) < ⨆ m : ℕ, ℙ (A m) := by
    rw [← hA_mono.measure_iUnion, hUnion_one, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨m, hm⟩ := lt_iSup_iff.mp hlt
  exact ⟨K m, isCompact_toWeakSpace_closedBall H 0 (m : ℝ), hm⟩

/-- In any real Hilbert space `H`, an almost surely weakly convergent sequence in `WeakSpace ℝ H`
converges almost surely in compacts. -/
theorem tendstoAEInCompacts_of_tendsto_ae_weakSpace {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {Y : ℕ → Ω → WeakSpace ℝ H} {Y_inf : Ω → WeakSpace ℝ H}
    (hae : ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))) :
    TendstoAEInCompacts ℙ Y Y_inf :=
  (tendstoAEInCompacts_iff_ae_tendsto_and_isStronglyTight ℙ Y Y_inf).mpr
    ⟨hae, isStronglyTight_of_tendsto_ae_weakSpace hae⟩

/-- Consequently, the pushforward laws of an a.s. weakly convergent sequence of measurable maps
into `WeakSpace ℝ H` form a uniformly `τ_w`-tight family. -/
theorem isTightMeasureSet_range_of_ae_tendsto_weakSpace (H : Type*) {Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    [MeasurableSpace (WeakSpace ℝ H)] [OpensMeasurableSpace (WeakSpace ℝ H)]
    {Y : ℕ → Ω → WeakSpace ℝ H} {Y_inf : Ω → WeakSpace ℝ H}
    (hY : ∀ n, Measurable (Y n))
    (hae : ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))) :
    IsTightMeasureSet (Set.range fun n ↦ ℙ.map (Y n)) := by
  have _ : T2Space (WeakSpace ℝ H) := t2Space_weakSpace H
  exact isTightMeasureSet_range_map_of_isStronglyTight hY
    (isStronglyTight_of_tendsto_ae_weakSpace hae)

/-- Borel-measure variant of `isTightMeasureSet_range_of_ae_tendsto_weakSpace` on
`(WeakSpace ℝ H, borel _)`. -/
theorem isTightMeasureSet_range_borel_of_ae_tendsto_weakSpace {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {Y : ℕ → Ω → WeakSpace ℝ H} {Y_inf : Ω → WeakSpace ℝ H}
    (hY : ∀ n, @Measurable Ω (WeakSpace ℝ H) _ (borel _) (Y n))
    (hae : ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y_inf ω))) :
    @IsTightMeasureSet (WeakSpace ℝ H) (borel _) _
      (Set.range fun n ↦ @Measure.map Ω (WeakSpace ℝ H) _ (borel _) (Y n) ℙ) := by
  let _ : MeasurableSpace (WeakSpace ℝ H) := borel _
  have _ : BorelSpace (WeakSpace ℝ H) := ⟨rfl⟩
  exact isTightMeasureSet_range_of_ae_tendsto_weakSpace H hY hae

/-- On `WeakSpace ℝ H` for any real inner product space `H`, convergence via coupling implies
uniform `τ_w`-tightness. -/
theorem convergesViaCoupling_imp_uniformly_tauTight_weakSpace {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : ℕ → TightProbMeasure (WeakSpace ℝ H)} {μ_inf : TightProbMeasure (WeakSpace ℝ H)}
    (hconv : ConvergesViaCoupling μ μ_inf) :
    @IsTightMeasureSet (WeakSpace ℝ H) (borel _) _ (Set.range fun n ↦ (μ n).toMeasure) := by
  have _ : T2Space (WeakSpace ℝ H) := t2Space_weakSpace H
  exact convergesViaCoupling_imp_uniformly_tauTight_of_t2Space hconv

/-- A family `S : Set (TightProbMeasure X)` is **relatively compact with respect to `⇉`** if every
sequence in `S` admits a subsequence converging via coupling to some `κ : TightProbMeasure X`. -/
def IsRelativelyCompactCoupling {X : Type u} [TopologicalSpace X]
    (S : Set (TightProbMeasure X)) : Prop :=
  ∀ s : ℕ → TightProbMeasure X, (∀ n, s n ∈ S) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : TightProbMeasure X, ConvergesViaCoupling (s ∘ φ) κ

/-- Unfolding characterization of `IsRelativelyCompactCoupling`. -/
@[simp]
theorem isRelativelyCompactCoupling_iff {X : Type u} [TopologicalSpace X]
    (S : Set (TightProbMeasure X)) :
    IsRelativelyCompactCoupling S ↔
      ∀ s : ℕ → TightProbMeasure X, (∀ n, s n ∈ S) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ κ : TightProbMeasure X, ConvergesViaCoupling (s ∘ φ) κ :=
  Iff.rfl

/-- Characterization of `IsRelativelyCompactCoupling (Set.range μ)` in terms of arbitrary index
sequences `s : ℕ → ι`. -/
theorem isRelativelyCompactCoupling_range_iff {X : Type u} {ι : Type v} [TopologicalSpace X]
    (μ : ι → TightProbMeasure X) :
    IsRelativelyCompactCoupling (Set.range μ) ↔
      ∀ s : ℕ → ι, ∃ (φ : ℕ → ℕ) (κ : TightProbMeasure X),
        StrictMono φ ∧ ConvergesViaCoupling (fun k ↦ μ (s (φ k))) κ := by
  constructor
  · intro hrc s
    obtain ⟨φ, hφ, κ, hconv⟩ := hrc (fun n ↦ μ (s n)) fun n ↦ ⟨s n, rfl⟩
    exact ⟨φ, κ, hφ, hconv⟩
  · intro hidx t ht
    choose s hs using ht
    obtain ⟨φ, κ, hφ, hconv⟩ := hidx s
    refine ⟨φ, hφ, κ, ?_⟩
    have heq : t ∘ φ = fun k ↦ μ (s (φ k)) := funext fun k ↦ (hs (φ k)).symm
    rwa [heq]

private lemma eq_of_nhds_neBot_metric' {P : Type*} (d : MetricSpace P) {q p : P}
    (h : NeBot (@nhds P d.toUniformSpace.toTopologicalSpace q ⊓
      @nhds P d.toUniformSpace.toTopologicalSpace p)) : q = p := by
  let _ : MetricSpace P := d; exact eq_of_nhds_neBot h

private lemma isSeqCompact_of_isCompact_metric' {P : Type*} (d : MetricSpace P) {K : Set P}
    (hK : @IsCompact P d.toUniformSpace.toTopologicalSpace K) :
    @IsSeqCompact P d.toUniformSpace.toTopologicalSpace K := by
  let _ : MetricSpace P := d; exact hK.isSeqCompact

private lemma tendsto_in_compact_of_le_metric {P : Type*} [τ : TopologicalSpace P]
    (d : MetricSpace P) (hd_le : τ ≤ d.toUniformSpace.toTopologicalSpace)
    {K : Set P} (hK : @IsCompact P τ K) {u : ℕ → P} {p : P} (hu : ∀ n, u n ∈ K)
    (htend_d : Tendsto u atTop (@nhds P d.toUniformSpace.toTopologicalSpace p)) :
    Tendsto u atTop (𝓝 p) := by
  rw [tendsto_nhds]
  intro U hU hpU
  by_contra hnot
  obtain ⟨φ, hφ_mono, hφ_nmem⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
  let F : Filter P := Filter.map (u ∘ φ) atTop
  obtain ⟨q, -, hq⟩ := hK (show F ≤ 𝓟 K from Filter.le_principal_iff.mpr
    (Filter.eventually_map.mpr (Eventually.of_forall fun k ↦ hu (φ k))))
  have hq_Uc : q ∈ Uᶜ := hU.isClosed_compl.closure_eq ▸ mem_closure_iff_clusterPt.mpr
    (hq.mono (show F ≤ 𝓟 Uᶜ from
      Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hφ_nmem))))
  have hqp : q = p := eq_of_nhds_neBot_metric' d
    (Filter.NeBot.mono hq (inf_le_inf (nhds_mono hd_le) (htend_d.comp hφ_mono.tendsto_atTop)))
  exact hq_Uc (hqp ▸ hpU)

/-- Any subset `S` whose closure in `couplingSequentialTopology X` is compact (for submetric
`X`) is relatively compact with respect to `⇉`. -/
theorem isRelativelyCompactCoupling_of_isCompact_closure {X : Type u} [TopologicalSpace X]
    (hsub : IsSubmetricSpace X) {S : Set (TightProbMeasure X)}
    (hcomp : @IsCompact (TightProbMeasure X) (couplingSequentialTopology X)
      (@closure (TightProbMeasure X) (couplingSequentialTopology X) S)) :
    IsRelativelyCompactCoupling S := by
  intro s hs
  let P := TightProbMeasure X
  let τ : TopologicalSpace P := couplingSequentialTopology X
  obtain ⟨d, hd_le⟩ :=
    (@isSubmetricSpace_iff P τ).mp (isSubmetricSpace_couplingSequentialTopology hsub)
  have hcomp_d : @IsCompact P d.toUniformSpace.toTopologicalSpace (@closure P τ S) := by
    have hcont : @Continuous P P τ d.toUniformSpace.toTopologicalSpace id :=
      (@continuous_id_iff_le P τ d.toUniformSpace.toTopologicalSpace).mpr hd_le
    simpa using @IsCompact.image P P τ d.toUniformSpace.toTopologicalSpace _ id hcomp hcont
  have hs_cl : ∀ n : ℕ, s n ∈ @closure P τ S := fun n ↦ @subset_closure P τ S (s n) (hs n)
  obtain ⟨κ, -, φ, hφ_mono, hφ_tend_d⟩ := isSeqCompact_of_isCompact_metric' d hcomp_d hs_cl
  have hφ_tend_tau : Tendsto (s ∘ φ) atTop (@nhds P τ κ) :=
    @tendsto_in_compact_of_le_metric P τ d hd_le (@closure P τ S) hcomp (s ∘ φ) κ
      (fun k ↦ hs_cl (φ k)) hφ_tend_d
  obtain ⟨ψ, hψ_mono, hconv⟩ :=
    (tendsto_couplingSequentialTopology_iff hsub (s ∘ φ) κ).mp hφ_tend_tau id strictMono_id
  exact ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, κ, hconv⟩

/-- Indexed-range specialization of `isRelativelyCompactCoupling_of_isCompact_closure`. -/
theorem isRelativelyCompactCoupling_range_of_isCompact_closure {X : Type u} {ι : Type v}
    [TopologicalSpace X] (hsub : IsSubmetricSpace X) (μ : ι → TightProbMeasure X)
    (hcomp : @IsCompact (TightProbMeasure X) (couplingSequentialTopology X)
      (@closure (TightProbMeasure X) (couplingSequentialTopology X) (Set.range μ))) :
    IsRelativelyCompactCoupling (Set.range μ) :=
  isRelativelyCompactCoupling_of_isCompact_closure hsub hcomp

/-- Every Borel probability measure on `WeakSpace ℝ H` over a separable real Hilbert space `H` is
automatically `τ_w`-tight. -/
theorem isTight_weakSpace_of_separable_hilbert (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace (WeakSpace ℝ H)] [BorelSpace (WeakSpace ℝ H)]
    (μ : Measure (WeakSpace ℝ H)) [IsProbabilityMeasure μ] :
    IsTightMeasureSet {μ} := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let e : H ≃ᵐ WeakSpace ℝ H := toWeakSpaceBorelEquiv H
  have _ : IsProbabilityMeasure (μ.map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have hν_tight := (isTightMeasureSet_singleton_iff_ofReal (μ.map e.symm)).mp
    MeasureTheory.isTightMeasureSet_singleton
  rw [isTightMeasureSet_singleton_iff_ofReal]
  intro ε hε
  obtain ⟨K, hKc, hKν⟩ := hν_tight ε hε
  refine ⟨toWeakSpace ℝ H '' K, hKc.image (toWeakSpaceCLM ℝ H).continuous, ?_⟩
  have hpre : e.symm ⁻¹' Kᶜ = (toWeakSpace ℝ H '' K)ᶜ := by
    ext w
    simp only [mem_preimage, mem_compl_iff, mem_image, toWeakSpaceBorelEquiv_symm_apply, e]
    exact ⟨fun hw ⟨x, hx, hxw⟩ ↦ hw (by simpa [← hxw] using hx),
      fun hw hx ↦ hw ⟨(toWeakSpace ℝ H).symm w, hx, (toWeakSpace ℝ H).apply_symm_apply w⟩⟩
  rwa [Measure.map_apply e.symm.measurable hKc.isClosed.measurableSet.compl, hpre] at hKν

private lemma bddAbove_weakSpace_measureReal {H : Type u} {α : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ν : α → TightProbMeasure (WeakSpace ℝ H)) (S : Set (WeakSpace ℝ H)) :
    @BddAbove ℝ _ (Set.range fun a ↦ (ν a).toMeasure.real S) := by
  let _ : MeasurableSpace (WeakSpace ℝ H) := borel (WeakSpace ℝ H)
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  have _ := (ν a).isProbabilityMeasure
  exact measureReal_le_one

/-- **Theorem (`(H, τ_w)` uniform tightness vs. coupling relative compactness)**: on a separable
real Hilbert space `H` equipped with the weak topology `τ_w`, a family `{μ_i}_{i ∈ ι}` of tight
Borel probability measures is uniformly `τ_w`-tight if and only if it is relatively compact with
respect to `⇉`. -/
theorem hilbert_weakSpace_uniformly_tauTight_iff_relativelyCompact
    {H : Type u} {ι : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (μ : ι → TightProbMeasure (WeakSpace ℝ H)) :
    @IsTightMeasureSet (WeakSpace ℝ H) (borel _) _ (Set.range fun i ↦ (μ i).toMeasure) ↔
      IsRelativelyCompactCoupling (Set.range μ) := by
  have hsub : IsSubmetricSpace (WeakSpace ℝ H) := isSubmetricSpace_weakSpace_of_separable H
  constructor
  · intro htight s hs
    have htight_s : @IsTightMeasureSet (WeakSpace ℝ H) (borel _) _
        (Set.range fun n ↦ (s n).toMeasure) := htight.subset <| by
      rintro _ ⟨n, rfl⟩; obtain ⟨i, hi⟩ := hs n; exact ⟨i, congrArg TightProbMeasure.toMeasure hi⟩
    obtain ⟨φ, κ, hφ, hconv⟩ :=
      exists_subseq_convergesViaCoupling_of_uniformly_tauTight hsub s htight_s
    exact ⟨φ, hφ, κ, hconv⟩
  · intro hrc
    by_contra hntight
    let _ : MeasurableSpace (WeakSpace ℝ H) := borel (WeakSpace ℝ H)
    have hntail : ¬ Tendsto (fun n : ℕ ↦ ⨆ i : ι, (μ i).toMeasure.real
        {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖}) atTop (𝓝 0) := by
      rwa [← weakSpace_isTightMeasureSet_range_iff_real_nat_norm_tail H
        (fun i ↦ (μ i).toMeasure) (fun i ↦ (μ i).isProbabilityMeasure)]
    have hι_ne : Nonempty ι := by
      by_contra hι
      have _ : IsEmpty ι := not_nonempty_iff.mp hι
      apply hntight
      rw [Set.range_eq_empty, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      exact fun _ _ ↦ ⟨∅, isCompact_empty, fun _ h ↦ h.elim⟩
    have hpos_sup : ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ε < ⨆ i : ι, (μ i).toMeasure.real
        {x : WeakSpace ℝ H | (N : ℝ) < ‖(toWeakSpace ℝ H).symm x‖} := by
      have hanti : Antitone (fun n : ℕ ↦ ⨆ i : ι, (μ i).toMeasure.real
          {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖}) := fun m n hmn ↦
        ciSup_mono (bddAbove_weakSpace_measureReal μ _) fun i ↦ by
          have _ := (μ i).isProbabilityMeasure
          exact measureReal_mono (fun x hx ↦
              (Nat.cast_le.mpr hmn : (m : ℝ) ≤ (n : ℝ)).trans_lt hx) (measure_ne_top _ _)
      rw [Metric.tendsto_atTop] at hntail
      push Not at hntail
      obtain ⟨ε, hε_pos, hfreq⟩ := hntail
      refine ⟨ε / 2, half_pos hε_pos, fun N ↦ ?_⟩
      obtain ⟨n, hn, hdist⟩ := hfreq N
      have hnn : 0 ≤ ⨆ i : ι, (μ i).toMeasure.real
          {x : WeakSpace ℝ H | (n : ℝ) < ‖(toWeakSpace ℝ H).symm x‖} :=
        hι_ne.elim fun i₀ ↦
          measureReal_nonneg.trans (le_ciSup (bddAbove_weakSpace_measureReal μ _) i₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
      exact lt_of_lt_of_le (by linarith) (hdist.trans (hanti hn))
    obtain ⟨ε, hε_pos, hsup⟩ := hpos_sup
    choose s hs using fun N ↦ (lt_ciSup_iff (bddAbove_weakSpace_measureReal μ _)).mp (hsup N)
    obtain ⟨φ, hφ, κ, hconv⟩ := hrc (fun N ↦ μ (s N)) fun N ↦ ⟨s N, rfl⟩
    have hlim := (weakSpace_isTightMeasureSet_range_iff_real_nat_norm_tail H
      (fun k ↦ (μ (s (φ k))).toMeasure) (fun k ↦ (μ (s (φ k))).isProbabilityMeasure)).mp
      (convergesViaCoupling_imp_uniformly_tauTight_weakSpace hconv)
    have hlower : ∀ N : ℕ, ε < ⨆ k : ℕ, (μ (s (φ k))).toMeasure.real
        {x : WeakSpace ℝ H | (N : ℝ) < ‖(toWeakSpace ℝ H).symm x‖} := fun N ↦ by
      have _ := (μ (s (φ N))).isProbabilityMeasure
      exact (hs (φ N)).trans_le ((measureReal_mono (fun _ hx ↦
          (Nat.cast_le.mpr (hφ.id_le N) : (N : ℝ) ≤ (φ N : ℝ)).trans_lt hx)
        (measure_ne_top _ _)).trans
          (le_ciSup (bddAbove_weakSpace_measureReal (fun k ↦ μ (s (φ k))) _) N))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds hε_pos))
    exact (hlower N).not_ge (hN N le_rfl).le

/-- Indexed-subsequence form of `hilbert_weakSpace_uniformly_tauTight_iff_relativelyCompact`
for `μ : ι → TightProbMeasure (WeakSpace ℝ H)`. -/
theorem hilbert_weakSpace_uniformly_tauTight_iff_subseq_convergesViaCoupling
    {H : Type u} {ι : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (μ : ι → TightProbMeasure (WeakSpace ℝ H)) :
    @IsTightMeasureSet (WeakSpace ℝ H) (borel _) _ (Set.range fun i ↦ (μ i).toMeasure) ↔
      ∀ s : ℕ → ι, ∃ (φ : ℕ → ℕ) (κ : TightProbMeasure (WeakSpace ℝ H)),
        StrictMono φ ∧ ConvergesViaCoupling (fun k ↦ μ (s (φ k))) κ := by
  rw [hilbert_weakSpace_uniformly_tauTight_iff_relativelyCompact μ,
    isRelativelyCompactCoupling_range_iff]

/-- Probability-measure form of `hilbert_weakSpace_uniformly_tauTight_iff_relativelyCompact` on
`(WeakSpace ℝ H, borel _)`. -/
theorem hilbert_weakSpace_probabilityMeasure_uniformly_tauTight_iff_relativelyCompact
    {H : Type u} {ι : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (μ : ι → @MeasureTheory.ProbabilityMeasure (WeakSpace ℝ H) (borel _)) :
    @IsTightMeasureSet (WeakSpace ℝ H) (borel _) _
        (Set.range fun i ↦
          @MeasureTheory.ProbabilityMeasure.toMeasure (WeakSpace ℝ H) (borel _) (μ i)) ↔
      let htight : ∀ i, @IsTightMeasureSet (WeakSpace ℝ H) (borel _) _
          {@MeasureTheory.ProbabilityMeasure.toMeasure (WeakSpace ℝ H) (borel _) (μ i)} :=
        fun i ↦ by
          let _ : MeasurableSpace (WeakSpace ℝ H) := borel _
          have _ : BorelSpace (WeakSpace ℝ H) := ⟨rfl⟩
          exact isTight_weakSpace_of_separable_hilbert H
            (@MeasureTheory.ProbabilityMeasure.toMeasure (WeakSpace ℝ H) (borel _) (μ i))
      let μ' : ι → TightProbMeasure (WeakSpace ℝ H) := fun i ↦
        ⟨@MeasureTheory.ProbabilityMeasure.toMeasure (WeakSpace ℝ H) (borel _) (μ i),
          (μ i).prop, htight i⟩
      IsRelativelyCompactCoupling (Set.range μ') := by
  let _ : MeasurableSpace (WeakSpace ℝ H) := borel _
  have _ : BorelSpace (WeakSpace ℝ H) := ⟨rfl⟩
  let htight : ∀ i, IsTightMeasureSet {(μ i : Measure (WeakSpace ℝ H))} := fun i ↦
    isTight_weakSpace_of_separable_hilbert H (μ i : Measure (WeakSpace ℝ H))
  let μ' : ι → TightProbMeasure (WeakSpace ℝ H) := fun i ↦
    ⟨(μ i : Measure (WeakSpace ℝ H)), (μ i).prop, htight i⟩
  simpa [μ'] using hilbert_weakSpace_uniformly_tauTight_iff_relativelyCompact μ'

/-- Each Fernique measure `ferniqueMeasure n` is `τ_w`-tight on `WeakSpace ℝ ℓ²(ℕ)`. -/
theorem isTight_ferniqueMeasure (n : ℕ) :
    @IsTightMeasureSet (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (borel _) _ {ferniqueMeasure n} := by
  let _ : MeasurableSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := borel _
  have _ : BorelSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := ⟨rfl⟩
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have _ := isProbabilityMeasure_ferniqueMeasure n
  exact isTight_weakSpace_of_separable_hilbert _ (ferniqueMeasure n)

/-- Package `ferniqueMeasure n` as a `TightProbMeasure` on `WeakSpace ℝ ℓ²(ℕ)`. -/
def ferniqueTightProbMeasure (n : ℕ) :
    TightProbMeasure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  ⟨ferniqueMeasure n, isProbabilityMeasure_ferniqueMeasure n, isTight_ferniqueMeasure n⟩

/-- Underlying Borel measure of `ferniqueTightProbMeasure n`. -/
@[simp]
theorem ferniqueTightProbMeasure_toMeasure (n : ℕ) :
    (ferniqueTightProbMeasure n).toMeasure = ferniqueMeasure n := by
  unfold ferniqueTightProbMeasure
  rfl

/-- Combined corollary with Fernique's counterexample: on `WeakSpace ℝ ℓ²(ℕ)`, `ferniqueMeasure`
converges weakly to `δ_0` in `ProbabilityMeasure`, yet is not relatively compact with respect to
`⇉` and does not converge in `couplingSequentialTopology`. -/
theorem fernique_not_relativelyCompactCoupling :
    ¬ IsRelativelyCompactCoupling (Set.range ferniqueTightProbMeasure) ∧
      ∀ κ : TightProbMeasure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
        ¬ Tendsto ferniqueTightProbMeasure atTop
            (@nhds (TightProbMeasure (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))
              (couplingSequentialTopology (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) κ) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  refine ⟨fun hrc ↦ ?_, fun κ htend ↦ ?_⟩
  · have htight_all :=
      (hilbert_weakSpace_uniformly_tauTight_iff_relativelyCompact
        ferniqueTightProbMeasure).mpr hrc
    simp only [ferniqueTightProbMeasure_toMeasure] at htight_all
    exact not_isTightMeasureSet_subseq_ferniqueMeasure id strictMono_id htight_all
  · have hsub := isSubmetricSpace_weakSpace_of_separable (lp (fun _ : ℕ ↦ ℝ) 2)
    obtain ⟨φ, hφ, hconv⟩ :=
      (tendsto_couplingSequentialTopology_iff hsub ferniqueTightProbMeasure κ).mp
        htend id strictMono_id
    have htight_sub := convergesViaCoupling_imp_uniformly_tauTight_weakSpace hconv
    simp only [ferniqueTightProbMeasure_toMeasure, Function.comp_apply] at htight_sub
    exact not_isTightMeasureSet_subseq_ferniqueMeasure φ hφ htight_sub

end

end

end Papers.arxiv_2610_35661
