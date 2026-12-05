module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_02298.Defs

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Papers.arxiv_2605_02298.UniversalApprox

/-!
# Coordinatewise Monotone Curve Cover Approximation Bounds

This module formalizes the singular-support linear-rate approximation upper bound and strict
positivity of `permApproxError` for permutons whose support is covered by finitely many
coordinatewise monotone curves:

1. **Coordinatewise monotone curve covers**:
   `IsCoordMonotoneCurve a b γ` (allowing each coordinate to be either `MonotoneOn` or `AntitoneOn`
   on `Set.Icc a b`) and `HasFiniteMonotoneCurveCover μ`.
2. **Linear `O(1 / n)` upper bound**:
   if `HasFiniteMonotoneCurveCover μ` holds, disjointifying the clamped curve pieces and placing
   quantile points along the continuous atomless cumulative mass functions produces an `n`-point
   configuration within rectangle discrepancy `2 k / n`, and two-stage permutation regularization
   yields `permApproxError n μ ≤ C / n` (`isBigO_monotoneCurveCover_permApproxError`).
3. **Zero planar area and strict positivity**:
   every coordinatewise monotone curve image has planar Lebesgue measure `0`, whence
   `volume μ.toMeasure.support = 0` and `0 < permApproxError n μ` for every `n ≥ 1`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2605.02298».IsCoordMonotoneCurve`,
  `Papers.«arxiv-2605.02298».isCoordMonotoneCurve_def`.
* `Papers.«arxiv-2605.02298».HasFiniteMonotoneCurveCover`,
  `Papers.«arxiv-2605.02298».hasFiniteMonotoneCurveCover_def`.
* `Papers.«arxiv-2605.02298».monotoneCurveCover_permApproxError_le`,
  `Papers.«arxiv-2605.02298».isBigO_monotoneCurveCover_permApproxError`,
  `Papers.«arxiv-2605.02298».monotoneCurveCover_permApproxError_pos`.

## Source correspondence

* Section 1, Theorem 1.1 part 3 (`\label{thm:universal_approximability}`) & Section 3 proof ->
  `IsCoordMonotoneCurve`, `HasFiniteMonotoneCurveCover`,
  `monotoneCurveCover_permApproxError_le`, `isBigO_monotoneCurveCover_permApproxError`,
  `monotoneCurveCover_permApproxError_pos`
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-- A continuous curve `γ : ℝ → ℝ × ℝ` on `[a, b]` (`a ≤ b`) is **coordinatewise monotone** when
each coordinate `Prod.fst ∘ γ` and `Prod.snd ∘ γ` is either `MonotoneOn` or `AntitoneOn` on
`Set.Icc a b`. -/
def IsCoordMonotoneCurve (a b : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧
    (MonotoneOn (Prod.fst ∘ γ) (Set.Icc a b) ∨ AntitoneOn (Prod.fst ∘ γ) (Set.Icc a b)) ∧
    (MonotoneOn (Prod.snd ∘ γ) (Set.Icc a b) ∨ AntitoneOn (Prod.snd ∘ γ) (Set.Icc a b))

/-- Definitional unfolding of `IsCoordMonotoneCurve`. -/
theorem isCoordMonotoneCurve_def (a b : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsCoordMonotoneCurve a b γ ↔
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧
        (MonotoneOn (Prod.fst ∘ γ) (Set.Icc a b) ∨ AntitoneOn (Prod.fst ∘ γ) (Set.Icc a b)) ∧
        (MonotoneOn (Prod.snd ∘ γ) (Set.Icc a b) ∨ AntitoneOn (Prod.snd ∘ γ) (Set.Icc a b)) := by
  rfl

/-- A permuton `μ` has a **finite coordinatewise monotone curve cover** if `μ.toMeasure.support`
is covered by finitely many images `γ i '' Set.Icc (a i) (b i)` of coordinatewise monotone curves.
-/
def HasFiniteMonotoneCurveCover (μ : ProbabilityTheory.Permuton) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → ℝ) (γ : Fin k → ℝ → ℝ × ℝ),
    (∀ i, IsCoordMonotoneCurve (a i) (b i) (γ i)) ∧
    μ.toMeasure.support ⊆ ⋃ i : Fin k, γ i '' Set.Icc (a i) (b i)

/-- Definitional unfolding of `HasFiniteMonotoneCurveCover`. -/
theorem hasFiniteMonotoneCurveCover_def (μ : ProbabilityTheory.Permuton) :
    HasFiniteMonotoneCurveCover μ ↔
      ∃ (k : ℕ) (a b : Fin k → ℝ) (γ : Fin k → ℝ → ℝ × ℝ),
        (∀ i, IsCoordMonotoneCurve (a i) (b i) (γ i)) ∧
        μ.toMeasure.support ⊆ ⋃ i : Fin k, γ i '' Set.Icc (a i) (b i) := by
  rfl

private lemma finset_sum_measure_apply_mc {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma permuton_measure_singleton (μ : ProbabilityTheory.Permuton) (p : ℝ × ℝ) :
    μ.toMeasure {p} = 0 := by
  refine measure_mono_null (t := Prod.fst ⁻¹' {p.1}) (fun q hq ↦ ?_) ?_
  · rw [Set.mem_singleton_iff] at hq
    simp [hq]
  · rw [← Measure.map_apply measurable_fst (MeasurableSet.singleton p.1)]
    exact measure_singleton (μ := μ.toMeasure.fst) p.1

private lemma permuton_support_subset_unitSquare (μ : ProbabilityTheory.Permuton) :
    μ.toMeasure.support ⊆ unitSquare := by
  intro p hp
  by_contra hnot
  rw [unitSquare_def] at hnot
  have hopen : IsOpen (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ :=
    (isClosed_Icc.prod isClosed_Icc).isOpen_compl
  have hpos := (Measure.mem_support_iff_forall p).mp hp _ (hopen.mem_nhds hnot)
  rw [μ.isPermuton.measure_compl_Icc_prod_Icc] at hpos
  exact lt_irrefl 0 hpos

private lemma clamp01_coordMonotone {a b : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsCoordMonotoneCurve a b γ) :
    let γ' : ℝ → ℝ × ℝ := fun t ↦ (max 0 (min (γ t).1 1), max 0 (min (γ t).2 1))
    IsCoordMonotoneCurve a b γ' ∧ (∀ t, γ' t ∈ unitSquare) ∧
      (∀ t, γ t ∈ unitSquare → γ' t = γ t) := by
  rw [isCoordMonotoneCurve_def] at hγ
  obtain ⟨hab, hcont, hfst, hsnd⟩ := hγ
  let cl : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hcl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hcl_mono : Monotone cl := fun x y hxy ↦
    max_le_max_left 0 (min_le_min_right 1 hxy)
  have hcl_mem (x : ℝ) : cl x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcl_id {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : cl x = x := by
    dsimp [cl]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  refine ⟨?_, fun t ↦ ⟨hcl_mem _, hcl_mem _⟩, fun t ht ↦ Prod.ext (hcl_id ht.1) (hcl_id ht.2)⟩
  rw [isCoordMonotoneCurve_def]
  refine ⟨hab, ?_, ?_, ?_⟩
  · exact (hcl_cont.comp_continuousOn (continuous_fst.comp_continuousOn hcont)).prodMk
      (hcl_cont.comp_continuousOn (continuous_snd.comp_continuousOn hcont))
  · rcases hfst with hm | ha
    · exact Or.inl (hcl_mono.comp_monotoneOn hm)
    · exact Or.inr (hcl_mono.comp_antitoneOn ha)
  · rcases hsnd with hm | ha
    · exact Or.inl (hcl_mono.comp_monotoneOn hm)
    · exact Or.inr (hcl_mono.comp_antitoneOn ha)

private lemma coordMonotone_between {a b : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsCoordMonotoneCurve a b γ) {t₁ t₂ t : ℝ}
    (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) (h1 : t₁ ≤ t) (h2 : t ≤ t₂) :
    (γ t).1 ∈ Set.Icc (min (γ t₁).1 (γ t₂).1) (max (γ t₁).1 (γ t₂).1) ∧
      (γ t).2 ∈ Set.Icc (min (γ t₁).2 (γ t₂).2) (max (γ t₁).2 (γ t₂).2) := by
  rw [isCoordMonotoneCurve_def] at hγ
  have ht : t ∈ Set.Icc a b := ⟨ht₁.1.trans h1, h2.trans ht₂.2⟩
  refine ⟨?_, ?_⟩
  · rcases hγ.2.2.1 with hm | ha
    · exact ⟨(min_le_left _ _).trans (hm ht₁ ht h1), (hm ht ht₂ h2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (ha ht ht₂ h2), (ha ht₁ ht h1).trans (le_max_left _ _)⟩
  · rcases hγ.2.2.2 with hm | ha
    · exact ⟨(min_le_left _ _).trans (hm ht₁ ht h1), (hm ht ht₂ h2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (ha ht ht₂ h2), (ha ht₁ ht h1).trans (le_max_left _ _)⟩

private lemma continuousOn_curvePieceCdf (μ : ProbabilityTheory.Permuton) {a b : ℝ}
    {γ : ℝ → ℝ × ℝ} (hγ : IsCoordMonotoneCurve a b γ) (S : Set (ℝ × ℝ)) :
    ContinuousOn (fun t ↦ μ.toMeasure.real ((γ '' Set.Icc a t) ∩ S)) (Set.Icc a b) := by
  have hγ_def := (isCoordMonotoneCurve_def a b γ).mp hγ
  have hcont := hγ_def.2.1
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let J (m : ℕ) : Set ℝ :=
    Set.Icc (max a (t₀ - 1 / ((m : ℝ) + 1))) (min b (t₀ + 1 / ((m : ℝ) + 1)))
  let C (m : ℕ) : Set (ℝ × ℝ) := γ '' J m
  have hJ_sub (m : ℕ) : J m ⊆ Set.Icc a b :=
    fun _ hx ↦ ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
  have hC_meas (m : ℕ) : MeasurableSet (C m) :=
    (isCompact_Icc.image_of_continuousOn (hcont.mono (hJ_sub m))).isClosed.measurableSet
  have hC_anti : Antitone C := fun m₁ m₂ hm ↦ by
    refine Set.image_mono fun s hs ↦ ?_
    have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hlo2 : t₀ - 1 / ((m₂ : ℝ) + 1) ≤ s := (le_max_right _ _).trans hs.1
    have hhi2 : s ≤ t₀ + 1 / ((m₂ : ℝ) + 1) := hs.2.trans (min_le_right _ _)
    exact ⟨max_le ((le_max_left _ _).trans hs.1) (by linarith),
      le_min (hs.2.trans (min_le_left _ _)) (by linarith)⟩
  have hC_inter : (⋂ m : ℕ, C m) = {γ t₀} := by
    ext q
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, fun hq m ↦ ?_⟩
    · choose s hs_mem hs_eq using hq
      have hs_tendsto : Tendsto s atTop (𝓝 t₀) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
        refine ⟨M, fun m hm ↦ ?_⟩
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h1 : 1 / ((m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ hm_pos]
          have hM' : 1 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
          have hMm : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
        have hlo : t₀ - 1 / ((m : ℝ) + 1) ≤ s m := (le_max_right _ _).trans (hs_mem m).1
        have hhi : s m ≤ t₀ + 1 / ((m : ℝ) + 1) := (hs_mem m).2.trans (min_le_right _ _)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hγ_tendsto : Tendsto (γ ∘ s) atTop (𝓝 (γ t₀)) :=
        (hcont t₀ ht₀).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hs_tendsto,
            Filter.Eventually.of_forall fun m ↦ hJ_sub m (hs_mem m)⟩)
      have hconst : Tendsto (γ ∘ s) atTop (𝓝 q) := by
        have heq : γ ∘ s = fun _ ↦ q := funext hs_eq
        rw [heq]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hconst hγ_tendsto
    · subst hq
      have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨t₀, ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩, rfl⟩
  have htend_m : Tendsto (fun m ↦ μ.toMeasure (C m)) atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun m ↦ (hC_meas m).nullMeasurableSet) hC_anti ⟨0, measure_ne_top μ.toMeasure (C 0)⟩
    rwa [hC_inter, permuton_measure_singleton μ (γ t₀)] at ht
  have htend_r : Tendsto (fun m ↦ μ.toMeasure.real (C m)) atTop (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_m
  obtain ⟨m, hm_lt⟩ := Metric.tendsto_atTop.mp htend_r ε hε
  have hm_eps : μ.toMeasure.real (C m) < ε := by
    have h := hm_lt m le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have ht_Jm : t ∈ J m := by
    rw [abs_lt] at hdist
    exact ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
  have ht₀_Jm : t₀ ∈ J m := by
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    exact ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hdiff_le {u v : ℝ} (_hau : a ≤ u) (huv : u ≤ v) (huJ : u ∈ J m) (hvJ : v ∈ J m) :
      0 ≤ μ.toMeasure.real ((γ '' Set.Icc a v) ∩ S) -
          μ.toMeasure.real ((γ '' Set.Icc a u) ∩ S) ∧
        μ.toMeasure.real ((γ '' Set.Icc a v) ∩ S) -
          μ.toMeasure.real ((γ '' Set.Icc a u) ∩ S) ≤ μ.toMeasure.real (C m) := by
    have hmono : μ.toMeasure.real ((γ '' Set.Icc a u) ∩ S) ≤
        μ.toMeasure.real ((γ '' Set.Icc a v) ∩ S) :=
      measureReal_mono (Set.inter_subset_inter_left S
        (Set.image_mono (Set.Icc_subset_Icc_right huv)))
    have hcov_uv : (γ '' Set.Icc a v) ∩ S ⊆ ((γ '' Set.Icc a u) ∩ S) ∪ C m := by
      rintro p ⟨⟨s, hs, rfl⟩, hpS⟩
      rcases le_or_gt s u with hsu | hus
      · exact Or.inl ⟨⟨s, ⟨hs.1, hsu⟩, rfl⟩, hpS⟩
      · exact Or.inr ⟨s, ⟨huJ.1.trans hus.le, hs.2.trans hvJ.2⟩, rfl⟩
    have hunion :=
      (measureReal_mono (μ := μ.toMeasure) hcov_uv (measure_ne_top _ _)).trans
        (measureReal_union_le (μ := μ.toMeasure) _ _)
    exact ⟨sub_nonneg.mpr hmono, by linarith⟩
  rcases le_total t t₀ with htt₀ | ht₀t
  · obtain ⟨h0, hle⟩ := hdiff_le ht.1 htt₀ ht_Jm ht₀_Jm
    rw [abs_sub_comm, abs_of_nonneg h0]
    exact hle.trans_lt hm_eps
  · obtain ⟨h0, hle⟩ := hdiff_le ht₀.1 ht₀t ht₀_Jm ht_Jm
    rw [abs_of_nonneg h0]
    exact hle.trans_lt hm_eps

/-- If `μ.toMeasure.support` can be covered by finitely many coordinatewise monotone curves, then
there exists `C > 0` such that `permApproxError n μ ≤ C / n` for every `n ≥ 1`. -/
theorem monotoneCurveCover_permApproxError_le {μ : ProbabilityTheory.Permuton}
    (hcov : HasFiniteMonotoneCurveCover μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], permApproxError n μ ≤ C / (n : ℝ) := by
  classical
  rw [hasFiniteMonotoneCurveCover_def] at hcov
  obtain ⟨k, a, b, γ₀, hγ₀, hsupp₀⟩ := hcov
  let γ (i : Fin k) (t : ℝ) : ℝ × ℝ :=
    (max 0 (min (γ₀ i t).1 1), max 0 (min (γ₀ i t).2 1))
  have hγ_props (i : Fin k) := clamp01_coordMonotone (hγ₀ i)
  have hγ (i : Fin k) : IsCoordMonotoneCurve (a i) (b i) (γ i) := (hγ_props i).1
  have hγ_unit (i : Fin k) (t : ℝ) : γ i t ∈ unitSquare := (hγ_props i).2.1 t
  let K (i : Fin k) : Set (ℝ × ℝ) := γ i '' Set.Icc (a i) (b i)
  have hK_meas (i : Fin k) : MeasurableSet (K i) :=
    (isCompact_Icc.image_of_continuousOn
      ((isCoordMonotoneCurve_def _ _ _).mp (hγ i)).2.1).isClosed.measurableSet
  have hsupp_K : μ.toMeasure.support ⊆ ⋃ i : Fin k, K i := by
    intro p hp
    have hp_u : p ∈ unitSquare := permuton_support_subset_unitSquare μ hp
    obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.mp (hsupp₀ hp)
    exact Set.mem_iUnion.mpr ⟨i, t, ht, (hγ_props i).2.2 t hp_u⟩
  let S (i : Fin k) : Set (ℝ × ℝ) :=
    K i \ ⋃ j ∈ Finset.univ.filter (· < i), K j
  have hS_meas (i : Fin k) : MeasurableSet (S i) :=
    (hK_meas i).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hK_meas j)
  have hS_sub_K (i : Fin k) : S i ⊆ K i := Set.sdiff_subset
  have hS_disj : Pairwise fun i j : Fin k ↦ Disjoint (S i) (S j) := by
    intro i j hne
    refine Set.disjoint_left.mpr fun p hpi hpj ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpj.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) hpi.1)
    · exact hpi.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩) hpj.1)
  have hS_union : (⋃ i : Fin k, S i) = ⋃ i : Fin k, K i := by
    ext p
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨i, hp⟩ ↦ ⟨i, hp.1⟩, fun ⟨i₀, hp₀⟩ ↦ ?_⟩
    let U := Finset.univ.filter fun j : Fin k ↦ p ∈ K j
    have hU_ne : U.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hp₀⟩⟩
    let m := U.min' hU_ne
    have hm_in : p ∈ K m := (Finset.mem_filter.mp (Finset.min'_mem U hU_ne)).2
    refine ⟨m, hm_in, fun hprev ↦ ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hprev
    obtain ⟨j, hj_lt, hjK⟩ := hprev
    have hm_le : m ≤ j := Finset.min'_le U j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjK⟩)
    exact hj_lt.not_ge hm_le
  have hcompl_null : μ.toMeasure (⋃ i : Fin k, S i)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (hsupp_K.trans_eq hS_union.symm))
      Measure.measure_compl_support
  have hμ_decomp {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
      μ.toMeasure.real E = ∑ i : Fin k, μ.toMeasure.real (E ∩ S i) := by
    have hae : E =ᵐ[μ.toMeasure] ⋃ i : Fin k, (E ∩ S i) := by
      filter_upwards [ae_iff.mpr hcompl_null] with p hp
      rw [← Set.inter_iUnion]
      exact ⟨fun h ↦ ⟨h, hp⟩, fun ⟨h, _⟩ ↦ h⟩
    rw [measureReal_congr hae,
      measureReal_iUnion_fintype
        (fun i j hne ↦ (hS_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
        (fun i ↦ hE.inter (hS_meas i))]
  let w (i : Fin k) : ℝ := μ.toMeasure.real (S i)
  have hw_sum : ∑ i : Fin k, w i = 1 := by
    have h1 := hμ_decomp MeasurableSet.univ
    rw [probReal_univ] at h1
    simpa [w, Set.univ_inter] using h1.symm
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk_eq
    simp at hw_sum
  let F (i : Fin k) (t : ℝ) : ℝ := μ.toMeasure.real ((γ i '' Set.Icc (a i) t) ∩ S i)
  have hF_cont (i : Fin k) : ContinuousOn (F i) (Set.Icc (a i) (b i)) :=
    continuousOn_curvePieceCdf μ (hγ i) (S i)
  have hF_mono (i : Fin k) : Monotone (F i) := fun t₁ t₂ htt ↦
    measureReal_mono
      (Set.inter_subset_inter_left _ (Set.image_mono (Set.Icc_subset_Icc_right htt)))
  have hF_left (i : Fin k) : F i (a i) = 0 := by
    have hnull : μ.toMeasure ((γ i '' Set.Icc (a i) (a i)) ∩ S i) = 0 := by
      refine measure_mono_null (t := {γ i (a i)}) ?_ (permuton_measure_singleton μ _)
      rintro p ⟨⟨t, ht, rfl⟩, _⟩
      have hta : t = a i := le_antisymm ht.2 ht.1
      simp [hta]
    dsimp [F]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hF_right (i : Fin k) : F i (b i) = w i := by
    dsimp [F, w]
    rw [Set.inter_eq_right.mpr (hS_sub_K i)]
  let B (r : ℕ) : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < r), w j
  have hB_zero : B 0 = 0 := by simp [B]
  have hB_top : B k = 1 := by
    have hf : (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < k) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.isLt
    dsimp [B]
    rw [hf, hw_sum]
  have hB_succ (i : Fin k) : B ((i : ℕ) + 1) = B (i : ℕ) + w i := by
    dsimp [B]
    have hf : (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < (i : ℕ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun he ↦ Or.inl (Fin.ext he)),
        fun h ↦ h.elim (fun hj ↦ by subst hj; omega) (fun hj ↦ by omega)⟩
    have hni : i ∉ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < (i : ℕ)) := by simp
    rw [hf, Finset.sum_insert hni, add_comm]
  have hB_mono : Monotone B := fun r₁ r₂ hle ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (Finset.mem_filter.mp hj).2.trans_le hle⟩)
      (fun _ _ _ ↦ measureReal_nonneg)
  refine ⟨24 * (k : ℝ) + 24, by positivity, fun n _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hex_pt : ∀ q : Fin n, ∃ (iq : Fin k) (sq : ℝ),
      sq ∈ Set.Icc (a iq) (b iq) ∧ γ iq sq ∈ S iq ∧
      B (iq : ℕ) ≤ ((q : ℝ) + 1 / 2) / (n : ℝ) ∧
      ((q : ℝ) + 1 / 2) / (n : ℝ) < B ((iq : ℕ) + 1) ∧
      ((q : ℝ) + 1 / 2) / (n : ℝ) ≤ B (iq : ℕ) + F iq sq ∧
      B (iq : ℕ) + F iq sq ≤ ((q : ℝ) + 1 / 2) / (n : ℝ) + 1 / (4 * (n : ℝ)) := by
    intro q
    let uq : ℝ := ((q : ℝ) + 1 / 2) / (n : ℝ)
    have huq_0 : 0 ≤ uq := by dsimp [uq]; positivity
    have huq_1 : uq < 1 := by
      dsimp [uq]
      rw [div_lt_one hn_pos]
      have : (q : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.isLt
      linarith
    let U := Finset.univ.filter fun j : Fin k ↦ B (j : ℕ) ≤ uq
    have hU_ne : U.Nonempty := by
      refine ⟨⟨0, hk_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [hB_zero] using huq_0
    let iq : Fin k := U.max' hU_ne
    have hBi_le : B (iq : ℕ) ≤ uq := (Finset.mem_filter.mp (Finset.max'_mem U hU_ne)).2
    have hBi_gt : uq < B ((iq : ℕ) + 1) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt iq.isLt) with hlt | heq
      · by_contra hle
        push Not at hle
        let j1 : Fin k := ⟨(iq : ℕ) + 1, hlt⟩
        have hj1 : j1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hle⟩
        have hij : j1 ≤ iq := Finset.le_max' U j1 hj1
        change (iq : ℕ) + 1 ≤ (iq : ℕ) at hij
        omega
      · have heq' : (iq : ℕ) + 1 = k := heq
        rw [heq', hB_top]
        exact huq_1
    let yq : ℝ := uq - B (iq : ℕ)
    have hyq_nn : 0 ≤ yq := sub_nonneg.mpr hBi_le
    have hyq_lt : yq < w iq := by
      have := hB_succ iq
      dsimp [yq]
      linarith
    let δq : ℝ := min (w iq - yq) (1 / (4 * (n : ℝ)))
    have hδq_pos : 0 < δq := lt_min (sub_pos.mpr hyq_lt) (by positivity)
    have hab_i : a iq ≤ b iq := ((isCoordMonotoneCurve_def _ _ _).mp (hγ iq)).1
    have hivt1 : yq ∈ Set.Icc (F iq (a iq)) (F iq (b iq)) := by
      rw [hF_left, hF_right]
      exact ⟨hyq_nn, hyq_lt.le⟩
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc hab_i (hF_cont iq) hivt1
    have hivt2 : yq + δq ∈ Set.Icc (F iq t₁) (F iq (b iq)) := by
      rw [ht₁_eq, hF_right]
      have hmin_l := min_le_left (w iq - yq) (1 / (4 * (n : ℝ)))
      exact ⟨by linarith, by dsimp [δq]; linarith⟩
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc ht₁_mem.2
      ((hF_cont iq).mono (Set.Icc_subset_Icc_left ht₁_mem.1)) hivt2
    have hex_s : ∃ sq ∈ Set.Icc t₁ t₂, γ iq sq ∈ S iq := by
      by_contra hno
      push Not at hno
      have hsub : (γ iq '' Set.Icc (a iq) t₂) ∩ S iq ⊆ (γ iq '' Set.Icc (a iq) t₁) ∩ S iq := by
        rintro p ⟨⟨s, hs, rfl⟩, hpS⟩
        rcases le_or_gt s t₁ with hst₁ | ht₁s
        · exact ⟨⟨s, ⟨hs.1, hst₁⟩, rfl⟩, hpS⟩
        · exact absurd hpS (hno s ⟨ht₁s.le, hs.2⟩)
      have hle : F iq t₂ ≤ F iq t₁ := measureReal_mono hsub
      rw [ht₁_eq, ht₂_eq] at hle
      linarith
    obtain ⟨sq, hsq_mem, hsq_S⟩ := hex_s
    have hsq_ab : sq ∈ Set.Icc (a iq) (b iq) :=
      ⟨ht₁_mem.1.trans hsq_mem.1, hsq_mem.2.trans ht₂_mem.2⟩
    have hF_lo : yq ≤ F iq sq := ht₁_eq ▸ hF_mono iq hsq_mem.1
    have hF_hi : F iq sq ≤ yq + 1 / (4 * (n : ℝ)) := by
      calc F iq sq ≤ F iq t₂ := hF_mono iq hsq_mem.2
        _ = yq + δq := ht₂_eq
        _ ≤ yq + 1 / (4 * (n : ℝ)) := add_le_add_right (min_le_right _ _) yq
    exact ⟨iq, sq, hsq_ab, hsq_S, hBi_le, hBi_gt,
      by dsimp [yq, uq] at hF_lo ⊢; linarith,
      by dsimp [yq, uq] at hF_hi ⊢; linarith⟩
  choose iq sq hsq_ab hsq_S hBi_le hBi_gt hFq_lo hFq_hi using hex_pt
  let P (q : Fin n) : ℝ × ℝ := γ (iq q) (sq q)
  have hP_unit (q : Fin n) : P q ∈ unitSquare := hγ_unit (iq q) (sq q)
  have hrect_P : rectDist (pointConfigMeasure P) μ.toMeasure ≤ 2 * (k : ℝ) / (n : ℝ) := by
    rw [rectDist_def]
    refine csSup_le ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one,
      0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one, le_rfl, le_rfl, rfl⟩ ?_
    rintro _ ⟨x₁, _, x₂, _, y₁, _, y₂, _, _, _, rfl⟩
    let R : Set (ℝ × ℝ) := Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂
    have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hP_decomp : (pointConfigMeasure P).real R =
        ∑ i : Fin k, (pointConfigMeasure P).real (R ∩ S i) := by
      have hae : R =ᵐ[pointConfigMeasure P] ⋃ i : Fin k, (R ∩ S i) := by
        have hc0 : pointConfigMeasure P (⋃ i : Fin k, S i)ᶜ = 0 :=
          NumberTheory.Discrepancy.empiricalPointMeasure_compl_eq_zero
            (MeasurableSet.iUnion hS_meas) (fun q ↦ Set.mem_iUnion.mpr ⟨iq q, hsq_S q⟩)
        filter_upwards [ae_iff.mpr hc0] with p hp
        rw [← Set.inter_iUnion]
        exact ⟨fun h ↦ ⟨h, hp⟩, fun ⟨h, _⟩ ↦ h⟩
      rw [measureReal_congr hae,
        measureReal_iUnion_fintype
          (fun i j hne ↦ (hS_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
          (fun i ↦ hR_meas.inter (hS_meas i))]
    have hpiece_err (i : Fin k) :
        |(pointConfigMeasure P).real (R ∩ S i) - μ.toMeasure.real (R ∩ S i)| ≤
          2 / (n : ℝ) := by
      rcases Set.eq_empty_or_nonempty (R ∩ S i) with hemp | hne
      · rw [hemp, measureReal_empty, measureReal_empty, sub_self, abs_zero]
        positivity
      · let E : Set ℝ := (γ i) ⁻¹' R ∩ Set.Icc (a i) (b i)
        have hE_ne : E.Nonempty := by
          obtain ⟨p, hpR, hpS⟩ := hne
          obtain ⟨t, ht, rfl⟩ := hS_sub_K i hpS
          exact ⟨t, hpR, ht⟩
        have hE_comp : IsCompact E := by
          have hcont_i := ((isCoordMonotoneCurve_def _ _ _).mp (hγ i)).2.1
          have hclosed : IsClosed E := by
            dsimp only [E]
            rw [Set.inter_comm]
            exact hcont_i.preimage_isClosed_of_isClosed isClosed_Icc
              (isClosed_Icc.prod isClosed_Icc)
          exact IsCompact.of_isClosed_subset isCompact_Icc hclosed Set.inter_subset_right
        let u := sInf E
        let v := sSup E
        have huE : u ∈ E := hE_comp.sInf_mem hE_ne
        have hvE : v ∈ E := hE_comp.sSup_mem hE_ne
        have huv : u ≤ v := csInf_le hE_comp.bddBelow hvE
        have hE_eq : E = Set.Icc u v := by
          ext t
          refine ⟨fun ht ↦ ⟨csInf_le hE_comp.bddBelow ht, le_csSup hE_comp.bddAbove ht⟩,
            fun ⟨hut, htv⟩ ↦ ⟨?_, huE.2.1.trans hut, htv.trans hvE.2.2⟩⟩
          obtain ⟨hbt1, hbt2⟩ := coordMonotone_between (hγ i) huE.2 hvE.2 hut htv
          exact ⟨⟨(le_min huE.1.1.1 hvE.1.1.1).trans hbt1.1,
              hbt1.2.trans (max_le huE.1.1.2 hvE.1.1.2)⟩,
            ⟨(le_min huE.1.2.1 hvE.1.2.1).trans hbt2.1,
              hbt2.2.trans (max_le huE.1.2.2 hvE.1.2.2)⟩⟩
        have hRS_eq : R ∩ S i = (γ i '' Set.Icc u v) ∩ S i := by
          ext p
          refine ⟨fun ⟨hpR, hpS⟩ ↦ ?_, ?_⟩
          · obtain ⟨t, ht, rfl⟩ := hS_sub_K i hpS
            have htE : t ∈ E := ⟨hpR, ht⟩
            rw [hE_eq] at htE
            exact ⟨⟨t, htE, rfl⟩, hpS⟩
          · rintro ⟨⟨t, ht, rfl⟩, hpS⟩
            rw [← hE_eq] at ht
            exact ⟨ht.1, hpS⟩
        have hμ_piece : μ.toMeasure.real (R ∩ S i) = F i v - F i u := by
          rw [hRS_eq]
          let A₁ := (γ i '' Set.Icc (a i) u) ∩ S i
          let A₂ := (γ i '' Set.Icc u v) ∩ S i
          have hunion_eq : A₁ ∪ A₂ = (γ i '' Set.Icc (a i) v) ∩ S i := by
            rw [← Set.union_inter_distrib_right, ← Set.image_union,
              Set.Icc_union_Icc_eq_Icc huE.2.1 huv]
          have hinter_null : μ.toMeasure (A₁ ∩ A₂) = 0 := by
            refine measure_mono_null (t := {γ i u}) ?_ (permuton_measure_singleton μ _)
            rintro p ⟨⟨⟨t₁, ht₁, rfl⟩, _⟩, ⟨⟨t₂, ht₂, heq⟩, _⟩⟩
            have ht₁_ab : t₁ ∈ Set.Icc (a i) (b i) :=
              ⟨ht₁.1, ht₁.2.trans (huv.trans hvE.2.2)⟩
            have ht₂_ab : t₂ ∈ Set.Icc (a i) (b i) :=
              ⟨huE.2.1.trans ht₂.1, ht₂.2.trans hvE.2.2⟩
            obtain ⟨hb1, hb2⟩ := coordMonotone_between (hγ i) ht₁_ab ht₂_ab ht₁.2 ht₂.1
            have heq1 : (γ i t₂).1 = (γ i t₁).1 := congrArg Prod.fst heq
            have heq2 : (γ i t₂).2 = (γ i t₁).2 := congrArg Prod.snd heq
            rw [heq1, min_self, max_self, Set.mem_Icc] at hb1
            rw [heq2, min_self, max_self, Set.mem_Icc] at hb2
            exact Set.mem_singleton_iff.mpr
              (Prod.ext (le_antisymm hb1.1 hb1.2) (le_antisymm hb2.1 hb2.2))
          have hA₂_meas : MeasurableSet A₂ := by
            dsimp only [A₂]
            rw [← hRS_eq]
            exact hR_meas.inter (hS_meas i)
          have hadd := measureReal_union_add_inter (μ := μ.toMeasure) (s := A₁) hA₂_meas
          have hzero : μ.toMeasure.real (A₁ ∩ A₂) = 0 := by
            rw [measureReal_def, hinter_null, ENNReal.toReal_zero]
          rw [hunion_eq, hzero, add_zero] at hadd
          dsimp [F]
          linarith
        let QR := Finset.univ.filter fun q : Fin n ↦ P q ∈ R ∩ S i
        rw [pointConfigMeasure_real_apply P (hR_meas.inter (hS_meas i)), hμ_piece]
        have hQR_iff (q : Fin n) : q ∈ QR ↔ iq q = i ∧ u ≤ sq q ∧ sq q ≤ v := by
          simp only [QR, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hpR, hpS⟩
            have hiq : iq q = i := by
              by_contra hne_i
              exact Set.disjoint_left.mp (hS_disj hne_i) (hsq_S q) hpS
            subst hiq
            have hsq_E : sq q ∈ E := ⟨hpR, hsq_ab q⟩
            rw [hE_eq] at hsq_E
            exact ⟨rfl, hsq_E.1, hsq_E.2⟩
          · rintro ⟨hiq, hu_le, hv_ge⟩
            subst hiq
            have hsq_E : sq q ∈ E := by
              rw [hE_eq]
              exact ⟨hu_le, hv_ge⟩
            exact ⟨hsq_E.1, hsq_S q⟩
        let α := (n : ℝ) * (B (i : ℕ) + F i u)
        let β := (n : ℝ) * (B (i : ℕ) + F i v)
        have hα_nn : 0 ≤ α := mul_nonneg hn_pos.le (add_nonneg
          (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) measureReal_nonneg)
        have hβ_le_n : β ≤ (n : ℝ) := by
          have hFv_le : F i v ≤ w i := hF_right i ▸ hF_mono i hvE.2.2
          have hBi1 : B ((i : ℕ) + 1) ≤ 1 := hB_top ▸ hB_mono (Nat.succ_le_of_lt i.isLt)
          have hsum_le : B (i : ℕ) + F i v ≤ 1 := by linarith [hB_succ i]
          exact mul_le_of_le_one_right hn_pos.le hsum_le
        have hQR_upper : (QR.card : ℝ) ≤ β - α + 2 := by
          rcases Finset.eq_empty_or_nonempty QR with hQR_emp | hQR_ne
          · rw [hQR_emp, Finset.card_empty, Nat.cast_zero]
            have hαβ : α ≤ β := mul_le_mul_of_nonneg_left
              (add_le_add_right (hF_mono i huv) _) hn_pos.le
            linarith
          · let qmin := QR.min' hQR_ne
            let qmax := QR.max' hQR_ne
            have hmin_in : iq qmin = i ∧ u ≤ sq qmin ∧ sq qmin ≤ v :=
              (hQR_iff qmin).mp (Finset.min'_mem QR hQR_ne)
            have hmax_in : iq qmax = i ∧ u ≤ sq qmax ∧ sq qmax ≤ v :=
              (hQR_iff qmax).mp (Finset.max'_mem QR hQR_ne)
            have hmin_lo : α - 3 / 4 ≤ (qmin : ℝ) := by
              have hF1 : F i u ≤ F (iq qmin) (sq qmin) := hmin_in.1.symm ▸ hF_mono i hmin_in.2.1
              have hhi := hFq_hi qmin
              rw [hmin_in.1] at hhi hF1
              have hmul := mul_le_mul_of_nonneg_left (by linarith :
                B (i : ℕ) + F i u ≤ ((qmin : ℝ) + 1 / 2) / (n : ℝ) + 1 / (4 * (n : ℝ))) hn_pos.le
              have hrhs : (n : ℝ) * (((qmin : ℝ) + 1 / 2) / (n : ℝ) + 1 / (4 * (n : ℝ))) =
                  (qmin : ℝ) + 3 / 4 := by field_simp [hn_ne]; ring
              dsimp [α]
              linarith
            have hmax_hi : (qmax : ℝ) ≤ β - 1 / 2 := by
              have hF2 : F (iq qmax) (sq qmax) ≤ F i v := hmax_in.1.symm ▸ hF_mono i hmax_in.2.2
              have hlo := hFq_lo qmax
              rw [hmax_in.1] at hlo hF2
              have hmul := mul_le_mul_of_nonneg_left (by linarith :
                ((qmax : ℝ) + 1 / 2) / (n : ℝ) ≤ B (i : ℕ) + F i v) hn_pos.le
              have hlhs : (n : ℝ) * (((qmax : ℝ) + 1 / 2) / (n : ℝ)) = (qmax : ℝ) + 1 / 2 := by
                field_simp [hn_ne]
              dsimp [β]
              linarith
            have hQR_sub : QR ⊆ Finset.univ.filter
                (fun q : Fin n ↦ (qmin : ℕ) ≤ (q : ℕ) ∧ (q : ℕ) ≤ (qmax : ℕ)) := fun q hq ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ q,
                Finset.min'_le QR q hq, Finset.le_max' QR q hq⟩
            have hcard_ivl : (Finset.univ.filter
                (fun q : Fin n ↦ (qmin : ℕ) ≤ (q : ℕ) ∧ (q : ℕ) ≤ (qmax : ℕ))).card ≤
                (qmax : ℕ) - (qmin : ℕ) + 1 := by
              trans (Finset.Icc (qmin : ℕ) (qmax : ℕ)).card
              · refine Finset.card_le_card_of_injOn (fun q ↦ (q : ℕ)) (fun q hq ↦ ?_)
                  (fun _ _ _ _ h ↦ Fin.ext h)
                have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
                exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr hq'.2)
              · rw [Nat.card_Icc]
                omega
            have hcard_le : (QR.card : ℝ) ≤ (qmax : ℝ) - (qmin : ℝ) + 1 := by
              have h1 := (Finset.card_le_card hQR_sub).trans hcard_ivl
              have hle_mm : (qmin : ℕ) ≤ (qmax : ℕ) :=
                Finset.min'_le QR qmax (Finset.max'_mem QR hQR_ne)
              have hcast : (((qmax : ℕ) - (qmin : ℕ) + 1 : ℕ) : ℝ) =
                  (qmax : ℝ) - (qmin : ℝ) + 1 := by
                rw [Nat.cast_add, Nat.cast_sub hle_mm, Nat.cast_one]
              exact hcast ▸ (by exact_mod_cast h1)
            linarith
        have hQR_lower : β - α - 2 ≤ (QR.card : ℝ) := by
          rcases le_or_gt (β - α) 2 with hsmall | hlarge
          · have : (0 : ℝ) ≤ (QR.card : ℝ) := Nat.cast_nonneg _
            linarith
          · let lo : ℕ := ⌊α + 1 / 2⌋₊
            let hi : ℕ := ⌈β - 3 / 4⌉₊ - 1
            have hlo_gt : α - 1 / 2 < (lo : ℝ) := by
              have := Nat.lt_floor_add_one (α + 1 / 2)
              dsimp [lo]
              linarith
            have hlo_le : (lo : ℝ) ≤ α + 1 / 2 := Nat.floor_le (by linarith)
            have hβ_pos : 0 < β - 3 / 4 := by linarith
            have hceil_pos : 1 ≤ ⌈β - 3 / 4⌉₊ := Nat.one_le_iff_ne_zero.mpr
              (Nat.ceil_pos.mpr hβ_pos).ne'
            have hhi_lt : (hi : ℝ) < β - 3 / 4 := by
              have hlt := Nat.ceil_lt_add_one hβ_pos.le
              have hcast : (hi : ℝ) = (⌈β - 3 / 4⌉₊ : ℝ) - 1 := by
                dsimp [hi]
                rw [Nat.cast_sub hceil_pos, Nat.cast_one]
              linarith
            have hhi_ge : β - 7 / 4 ≤ (hi : ℝ) := by
              have hge := Nat.le_ceil (β - 3 / 4)
              have hcast : (hi : ℝ) = (⌈β - 3 / 4⌉₊ : ℝ) - 1 := by
                dsimp [hi]
                rw [Nat.cast_sub hceil_pos, Nat.cast_one]
              linarith
            have hhi_lt_n : hi < n := by
              have : (hi : ℝ) < (n : ℝ) := by linarith
              exact_mod_cast this
            have hlo_le_hi : lo ≤ hi + 1 := by
              have : (lo : ℝ) < (hi : ℝ) + 2 := by linarith
              have hnat : lo < hi + 2 := by exact_mod_cast this
              omega
            have hin_QR : ∀ (m : ℕ) (hm : m ∈ Finset.Icc lo hi),
                (⟨m, (Finset.mem_Icc.mp hm).2.trans_lt hhi_lt_n⟩ : Fin n) ∈ QR := by
              intro m hm
              obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm
              let q : Fin n := ⟨m, hm_hi.trans_lt hhi_lt_n⟩
              have hq_lo : α - 1 / 2 < (q : ℝ) :=
                hlo_gt.trans_le (by exact_mod_cast hm_lo)
              have hq_hi : (q : ℝ) < β - 3 / 4 :=
                (by exact_mod_cast hm_hi : (q : ℝ) ≤ (hi : ℝ)).trans_lt hhi_lt
              have huq_gt : B (i : ℕ) + F i u < ((q : ℝ) + 1 / 2) / (n : ℝ) := by
                rw [lt_div_iff₀ hn_pos]
                dsimp [α] at hq_lo
                linarith
              have huq_lt : ((q : ℝ) + 1 / 2) / (n : ℝ) + 1 / (4 * (n : ℝ)) <
                  B (i : ℕ) + F i v := by
                have hmul :
                    (n : ℝ) * (((q : ℝ) + 1 / 2) / (n : ℝ) + 1 / (4 * (n : ℝ))) < β := by
                  have hlhs :
                      (n : ℝ) * (((q : ℝ) + 1 / 2) / (n : ℝ) + 1 / (4 * (n : ℝ))) =
                        (q : ℝ) + 3 / 4 := by
                    field_simp [hn_ne]
                    ring
                  linarith
                exact lt_of_mul_lt_mul_left hmul hn_pos.le
              have hiq_eq : iq q = i := by
                have hFv_le : F i v ≤ w i := hF_right i ▸ hF_mono i hvE.2.2
                have hBi_lo : B (i : ℕ) < ((q : ℝ) + 1 / 2) / (n : ℝ) :=
                  by linarith [show 0 ≤ F i u from measureReal_nonneg]
                have hBi_hi : ((q : ℝ) + 1 / 2) / (n : ℝ) < B ((i : ℕ) + 1) := by
                  have := hB_succ i
                  linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ)) by positivity]
                by_contra hne_i
                rcases lt_or_gt_of_ne hne_i with hlt | hgt
                · have hle : B ((iq q : ℕ) + 1) ≤ B (i : ℕ) :=
                    hB_mono (Nat.succ_le_of_lt hlt)
                  linarith [hBi_gt q]
                · have hle : B ((i : ℕ) + 1) ≤ B (iq q : ℕ) :=
                    hB_mono (Nat.succ_le_of_lt hgt)
                  linarith [hBi_le q]
              have hFu_lt : F i u < F i (sq q) := by
                have hlo := hFq_lo q
                rw [hiq_eq] at hlo
                linarith
              have hFv_gt : F i (sq q) < F i v := by
                have hhi := hFq_hi q
                rw [hiq_eq] at hhi
                linarith
              have hu_le : u ≤ sq q := by
                by_contra hlt
                push Not at hlt
                exact hFu_lt.not_ge (hF_mono i hlt.le)
              have hv_ge : sq q ≤ v := by
                by_contra hgt
                push Not at hgt
                exact hFv_gt.not_ge (hF_mono i hgt.le)
              exact (hQR_iff q).mpr ⟨hiq_eq, hu_le, hv_ge⟩
            have hcard_ge : (Finset.Icc lo hi).card ≤ QR.card := by
              refine Finset.card_le_card_of_injOn
                (fun m ↦ if hm : m < n then ⟨m, hm⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
                (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
              · dsimp only
                have hm' := Finset.mem_coe.mp hm
                have hm_lt : m < n := (Finset.mem_Icc.mp hm').2.trans_lt hhi_lt_n
                rw [dite_eq_left_of_eq_true (eq_true hm_lt)]
                exact Finset.mem_coe.mpr (hin_QR m hm')
              · dsimp only at heq
                have hm₁_lt : m₁ < n :=
                  (Finset.mem_Icc.mp (Finset.mem_coe.mp hm₁)).2.trans_lt hhi_lt_n
                have hm₂_lt : m₂ < n :=
                  (Finset.mem_Icc.mp (Finset.mem_coe.mp hm₂)).2.trans_lt hhi_lt_n
                rw [dite_eq_left_of_eq_true (eq_true hm₁_lt),
                  dite_eq_left_of_eq_true (eq_true hm₂_lt)] at heq
                exact congrArg Fin.val heq
            have hIcc_card : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
              rw [Nat.card_Icc]
              have hcast : ((hi + 1 - lo : ℕ) : ℝ) = ((hi + 1 : ℕ) : ℝ) - (lo : ℝ) :=
                Nat.cast_sub hlo_le_hi
              rw [hcast, Nat.cast_add, Nat.cast_one]
            have hreal_ge : (hi : ℝ) + 1 - (lo : ℝ) ≤ (QR.card : ℝ) := by
              rw [← hIcc_card]
              exact_mod_cast hcard_ge
            linarith
        have hba_eq : β - α = (n : ℝ) * (F i v - F i u) := by
          dsimp [α, β]
          ring
        have habs_card : |(QR.card : ℝ) - (n : ℝ) * (F i v - F i u)| ≤ 2 := by
          rw [abs_le, ← hba_eq]
          exact ⟨by linarith, by linarith⟩
        have hdiv := div_le_div_of_nonneg_right habs_card hn_pos.le
        have hlhs_eq : |(QR.card : ℝ) - (n : ℝ) * (F i v - F i u)| / (n : ℝ) =
            |(QR.card : ℝ) / (n : ℝ) - (F i v - F i u)| := by
          have hsub_eq : ((QR.card : ℝ) - (n : ℝ) * (F i v - F i u)) / (n : ℝ) =
              (QR.card : ℝ) / (n : ℝ) - (F i v - F i u) := by
            rw [sub_div, mul_div_cancel_left₀ _ hn_ne]
          rw [← hsub_eq, abs_div, abs_of_pos hn_pos]
        rwa [hlhs_eq] at hdiv
    rw [hP_decomp, hμ_decomp hR_meas, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin k, ((pointConfigMeasure P).real (R ∩ S i) - μ.toMeasure.real (R ∩ S i))|
        ≤ ∑ i : Fin k, |(pointConfigMeasure P).real (R ∩ S i) - μ.toMeasure.real (R ∩ S i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (2 / (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ hpiece_err i
      _ = 2 * (k : ℝ) / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  let C₁ : ℝ := 2 * (k : ℝ) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hstar_lt : starDist (pointConfigMeasure P) μ.toMeasure < C₁ / (n : ℝ) :=
    (starDist_le_rectDist _ _).trans_lt
      (hrect_P.trans_lt (div_lt_div_of_pos_right (by dsimp [C₁]; linarith) hn_pos))
  let τ : Equiv.Perm (Fin n) := inducedPermOfPoints P
  have hreg := ds_permutation_regularization hP_unit μ hC₁_pos hstar_lt
  have hstar_τ : starDist μ.toMeasure (permPointMeasure τ) ≤
      (6 * (k : ℝ) + 5) / (n : ℝ) := by
    calc starDist μ.toMeasure (permPointMeasure τ)
        ≤ starDist μ.toMeasure (pointConfigMeasure P) +
            starDist (pointConfigMeasure P) (permPointMeasure τ) := starDist_triangle _ _ _
      _ = starDist (pointConfigMeasure P) μ.toMeasure +
            starDist (pointConfigMeasure P) (permPointMeasure τ) := by
          rw [starDist_comm μ.toMeasure]
      _ ≤ 2 * (k : ℝ) / (n : ℝ) + (2 * C₁ + 3) / (n : ℝ) :=
          add_le_add ((starDist_le_rectDist _ _).trans hrect_P) hreg.le
      _ = (6 * (k : ℝ) + 5) / (n : ℝ) := by dsimp [C₁]; ring
  calc permApproxError n μ
      ≤ rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton τ).toMeasure :=
        permApproxError_le μ τ
    _ ≤ rectDist μ.toMeasure (permPointMeasure τ) +
          rectDist (permPointMeasure τ) (ProbabilityTheory.empiricalPermuton τ).toMeasure :=
        rectDist_triangle _ _ _
    _ ≤ 4 * starDist μ.toMeasure (permPointMeasure τ) + 4 / (n : ℝ) := by
        refine add_le_add (rectDist_le_four_mul_starDist _ _) ?_
        rw [rectDist_comm]
        exact rectDist_empiricalPermuton_permPointMeasure_le τ
    _ ≤ 4 * ((6 * (k : ℝ) + 5) / (n : ℝ)) + 4 / (n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hstar_τ (by norm_num)) le_rfl
    _ = (24 * (k : ℝ) + 24) / (n : ℝ) := by ring

/-- Big-`O` formulation `D_n(μ) = O(1 / n)` along `atTop` on `ℕ+` when `μ` has a finite
coordinatewise monotone curve cover. -/
theorem isBigO_monotoneCurveCover_permApproxError {μ : ProbabilityTheory.Permuton}
    (hcov : HasFiniteMonotoneCurveCover μ) :
    (fun n : ℕ+ ↦ permApproxError (n : ℕ) μ) =O[atTop]
      (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hup⟩ := monotoneCurveCover_permApproxError_le hcov
  rw [Asymptotics.isBigO_iff']
  refine ⟨C, hC, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hrhs_nn : 0 ≤ 1 / ((n : ℕ) : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (permApproxError_nonneg (n : ℕ) μ), abs_of_nonneg hrhs_nn, mul_one_div]
  exact hup (n : ℕ)

private lemma volume_image_coordMonotoneCurve_eq_zero {a b : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsCoordMonotoneCurve a b γ) :
    volume (γ '' Set.Icc a b) = 0 := by
  classical
  obtain ⟨hab, hcont, hfst, hsnd⟩ := (isCoordMonotoneCurve_def a b γ).mp hγ
  let s₁ : ℝ := if MonotoneOn (Prod.fst ∘ γ) (Set.Icc a b) then 1 else -1
  let s₂ : ℝ := if MonotoneOn (Prod.snd ∘ γ) (Set.Icc a b) then 1 else -1
  have hs₁_abs {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) (h12 : t₁ ≤ t₂) :
      |(γ t₂).1 - (γ t₁).1| = s₁ * ((γ t₂).1 - (γ t₁).1) := by
    dsimp [s₁]
    split_ifs with hm
    · have hle : (γ t₁).1 ≤ (γ t₂).1 := hm ht₁ ht₂ h12
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    · have hge : (γ t₂).1 ≤ (γ t₁).1 := (hfst.resolve_left hm) ht₁ ht₂ h12
      rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr hge)]
  have hs₂_abs {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) (h12 : t₁ ≤ t₂) :
      |(γ t₂).2 - (γ t₁).2| = s₂ * ((γ t₂).2 - (γ t₁).2) := by
    dsimp [s₂]
    split_ifs with hm
    · have hle : (γ t₁).2 ≤ (γ t₂).2 := hm ht₁ ht₂ h12
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    · have hge : (γ t₂).2 ≤ (γ t₁).2 := (hsnd.resolve_left hm) ht₁ ht₂ h12
      rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr hge)]
  let g (t : ℝ) : ℝ := s₁ * ((γ t).1 - (γ a).1) + s₂ * ((γ t).2 - (γ a).2)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_const.mul
      ((continuous_fst.comp_continuousOn hcont).sub continuousOn_const)).add
      (continuousOn_const.mul
        ((continuous_snd.comp_continuousOn hcont).sub continuousOn_const))
  have hg_diff {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) (h12 : t₁ ≤ t₂) :
      |(γ t₂).1 - (γ t₁).1| + |(γ t₂).2 - (γ t₁).2| = g t₂ - g t₁ := by
    rw [hs₁_abs ht₁ ht₂ h12, hs₂_abs ht₁ ht₂ h12]
    dsimp [g]
    ring
  have hg_mono : MonotoneOn g (Set.Icc a b) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    have := hg_diff ht₁ ht₂ h12
    have hnn : 0 ≤ |(γ t₂).1 - (γ t₁).1| + |(γ t₂).2 - (γ t₁).2| := by positivity
    linarith
  have hga : g a = 0 := by
    dsimp [g]
    ring
  let L : ℝ := g b
  have hL_nn : 0 ≤ L := hga ▸ hg_mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · refine measure_mono_null (t := {γ a}) ?_ (by
      rw [← Set.singleton_prod_singleton, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_singleton, zero_mul])
    rintro p ⟨t, ht, rfl⟩
    have h0 : |(γ t).1 - (γ a).1| + |(γ t).2 - (γ a).2| ≤ 0 := by
      rw [hg_diff (left_mem_Icc.mpr hab) ht ht.1, hga, sub_zero]
      exact (hg_mono ht (right_mem_Icc.mpr hab) ht.2).trans_eq hL0.symm
    have hx_le0 : |(γ t).1 - (γ a).1| ≤ 0 := by linarith [abs_nonneg ((γ t).2 - (γ a).2)]
    have hy_le0 : |(γ t).2 - (γ a).2| ≤ 0 := by linarith [abs_nonneg ((γ t).1 - (γ a).1)]
    have hx0 : (γ t).1 = (γ a).1 := sub_eq_zero.mp (abs_nonpos_iff.mp hx_le0)
    have hy0 : (γ t).2 = (γ a).2 := sub_eq_zero.mp (abs_nonpos_iff.mp hy_le0)
    exact Set.mem_singleton_iff.mpr (Prod.ext hx0 hy0)
  · have hbound (m : ℕ) (hm : 1 ≤ m) :
        volume (γ '' Set.Icc a b) ≤ ENNReal.ofReal (L ^ 2 / (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      let E (r : Fin m) : Set ℝ :=
        (g ⁻¹' Set.Icc ((r : ℝ) / (m : ℝ) * L) (((r : ℝ) + 1) / (m : ℝ) * L)) ∩ Set.Icc a b
      have hcov_E : Set.Icc a b ⊆ ⋃ r : Fin m, E r := by
        intro t ht
        have hgt_lo : 0 ≤ g t := hga ▸ hg_mono (left_mem_Icc.mpr hab) ht ht.1
        have hgt_hi : g t ≤ L := hg_mono ht (right_mem_Icc.mpr hab) ht.2
        let r₀ : ℕ := min (m - 1) ⌊(m : ℝ) * (g t / L)⌋₊
        have hr₀_lt : r₀ < m := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm zero_lt_one)
        refine Set.mem_iUnion.mpr ⟨⟨r₀, hr₀_lt⟩, ⟨?_, ?_⟩, ht⟩
        · dsimp [r₀]
          rcases le_total (m - 1) ⌊(m : ℝ) * (g t / L)⌋₊ with hmin | hmin
          · rw [min_eq_left hmin]
            have h1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) * (g t / L) := by
              have : ((m - 1 : ℕ) : ℝ) ≤ (⌊(m : ℝ) * (g t / L)⌋₊ : ℝ) := by exact_mod_cast hmin
              exact this.trans (Nat.floor_le (by positivity))
            rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
            have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
            rw [mul_assoc, div_mul_cancel₀ _ hL_pos.ne'] at h2
            linarith
          · rw [min_eq_right hmin]
            have h1 : (⌊(m : ℝ) * (g t / L)⌋₊ : ℝ) ≤ (m : ℝ) * (g t / L) :=
              Nat.floor_le (by positivity)
            rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
            have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
            rw [mul_assoc, div_mul_cancel₀ _ hL_pos.ne'] at h2
            linarith
        · dsimp [r₀]
          rcases le_total (m - 1) ⌊(m : ℝ) * (g t / L)⌋₊ with hmin | hmin
          · rw [min_eq_left hmin]
            have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              rw [Nat.cast_sub hm, Nat.cast_one]
              ring
            rw [hm1, div_self hm_pos.ne', one_mul]
            exact hgt_hi
          · rw [min_eq_right hmin]
            have h1 : (m : ℝ) * (g t / L) < (⌊(m : ℝ) * (g t / L)⌋₊ : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
            have h2 := mul_le_mul_of_nonneg_right h1.le hL_pos.le
            rw [mul_assoc, div_mul_cancel₀ _ hL_pos.ne'] at h2
            linarith
      have hslice (r : Fin m) :
          volume (γ '' E r) ≤ ENNReal.ofReal ((L / (m : ℝ)) ^ 2) := by
        rcases Set.eq_empty_or_nonempty (E r) with hemp | hne
        · rw [hemp, Set.image_empty, measure_empty]
          exact zero_le
        · have hcomp_E : IsCompact (E r) := by
            have hclosed : IsClosed (E r) := by
              dsimp [E]
              rw [Set.inter_comm]
              exact hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
            exact IsCompact.of_isClosed_subset isCompact_Icc hclosed Set.inter_subset_right
          let u := sInf (E r)
          let v := sSup (E r)
          have hu : u ∈ E r := hcomp_E.sInf_mem hne
          have hv : v ∈ E r := hcomp_E.sSup_mem hne
          have huv : u ≤ v := csInf_le hcomp_E.bddBelow hv
          let Box : Set (ℝ × ℝ) :=
            Set.Icc (min (γ u).1 (γ v).1) (max (γ u).1 (γ v).1) ×ˢ
              Set.Icc (min (γ u).2 (γ v).2) (max (γ u).2 (γ v).2)
          have hsub_Box : γ '' E r ⊆ Box := by
            rintro p ⟨t, ht, rfl⟩
            exact coordMonotone_between hγ hu.2 hv.2
              (csInf_le hcomp_E.bddBelow ht) (le_csSup hcomp_E.bddAbove ht)
          have hvol_Box : volume Box =
              ENNReal.ofReal (|(γ v).1 - (γ u).1| * |(γ v).2 - (γ u).2|) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
              max_sub_min_eq_abs, max_sub_min_eq_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
          have hsum_le : |(γ v).1 - (γ u).1| + |(γ v).2 - (γ u).2| ≤ L / (m : ℝ) := by
            rw [hg_diff hu.2 hv.2 huv]
            have h1 := hu.1.1
            have h2 := hv.1.2
            have hgap : (((r : ℝ) + 1) / (m : ℝ) * L) - ((r : ℝ) / (m : ℝ) * L) =
                L / (m : ℝ) := by ring
            linarith
          have hprod_le : |(γ v).1 - (γ u).1| * |(γ v).2 - (γ u).2| ≤ (L / (m : ℝ)) ^ 2 := by
            have ha1 := abs_nonneg ((γ v).1 - (γ u).1)
            have ha2 := abs_nonneg ((γ v).2 - (γ u).2)
            nlinarith
          exact (measure_mono hsub_Box).trans
            (hvol_Box.le.trans (ENNReal.ofReal_le_ofReal hprod_le))
      calc volume (γ '' Set.Icc a b)
          ≤ volume (γ '' ⋃ r : Fin m, E r) := measure_mono (Set.image_mono hcov_E)
        _ = volume (⋃ r : Fin m, γ '' E r) := by rw [Set.image_iUnion]
        _ ≤ ∑ r : Fin m, volume (γ '' E r) := measure_iUnion_fintype_le volume _
        _ ≤ ∑ _r : Fin m, ENNReal.ofReal ((L / (m : ℝ)) ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ hslice r
        _ = (m : ℝ≥0∞) * ENNReal.ofReal ((L / (m : ℝ)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal (L ^ 2 / (m : ℝ)) := by
            rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hm_pos.le]
            congr 1
            field_simp [hm_pos.ne']
    refine le_antisymm ?_ zero_le
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (L ^ 2 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact ge_of_tendsto' htend fun m ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using hbound (m + 1) (Nat.succ_pos m)

/-- If `μ.toMeasure.support` can be covered by finitely many coordinatewise monotone curves, then
`0 < permApproxError n μ` for every `n ≥ 1`. -/
theorem monotoneCurveCover_permApproxError_pos {μ : ProbabilityTheory.Permuton}
    (hcov : HasFiniteMonotoneCurveCover μ) (n : ℕ) [NeZero n] :
    0 < permApproxError n μ := by
  rw [hasFiniteMonotoneCurveCover_def] at hcov
  obtain ⟨k, a, b, γ, hγ, hsupp⟩ := hcov
  have hvol_supp : volume μ.toMeasure.support = 0 :=
    measure_mono_null hsupp
      (measure_iUnion_null fun i ↦ volume_image_coordMonotoneCurve_eq_zero (hγ i))
  obtain ⟨π, hπ⟩ := exists_perm_eq_permApproxError n μ
  rw [← hπ]
  have hemp_supp : (ProbabilityTheory.empiricalPermuton π).toMeasure μ.toMeasure.support = 0 := by
    rw [ProbabilityTheory.toMeasure_empiricalPermuton,
      ProbabilityTheory.empiricalPermutonMeasure_def, finset_sum_measure_apply_mc]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply'
      (ProbabilityTheory.measurableSet_empiricalCell n i (π i))]
    have h0 : volume (μ.toMeasure.support ∩ ProbabilityTheory.empiricalCell n i (π i)) = 0 :=
      measure_mono_null Set.inter_subset_left hvol_supp
    rw [h0, mul_zero]
  have hμ_supp : μ.toMeasure μ.toMeasure.support = 1 := by
    refine le_antisymm (prob_le_one (μ := μ.toMeasure)) ?_
    have huniv : (1 : ℝ≥0∞) = μ.toMeasure Set.univ := (measure_univ (μ := μ.toMeasure)).symm
    have hcov_u : (Set.univ : Set (ℝ × ℝ)) ⊆ μ.toMeasure.support ∪ μ.toMeasure.supportᶜ :=
      fun x _ ↦ em (x ∈ μ.toMeasure.support)
    calc (1 : ℝ≥0∞) = μ.toMeasure Set.univ := huniv
      _ ≤ μ.toMeasure μ.toMeasure.support + μ.toMeasure μ.toMeasure.supportᶜ :=
          (measure_mono hcov_u).trans (measure_union_le _ _)
      _ = μ.toMeasure μ.toMeasure.support := by rw [Measure.measure_compl_support, add_zero]
  have hne : μ ≠ ProbabilityTheory.empiricalPermuton π := fun heq ↦ by
    have : μ.toMeasure μ.toMeasure.support =
        (ProbabilityTheory.empiricalPermuton π).toMeasure μ.toMeasure.support := by
      rw [heq]
    rw [hμ_supp, hemp_supp] at this
    exact one_ne_zero this
  exact lt_of_le_of_ne (rectDist_nonneg _ _)
    (Ne.symm ((rectDist_eq_zero_iff μ (ProbabilityTheory.empiricalPermuton π)).not.mpr hne))

end Papers.arxiv_2605_02298
