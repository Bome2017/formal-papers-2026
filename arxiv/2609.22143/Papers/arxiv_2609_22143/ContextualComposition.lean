module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afjal Chowdhury, James Chen, Alan Edelman,
   "Using Composition Operators to Linearize LLM Semantic Transformations", arXiv:2609.22143
   (v1), https://arxiv.org/abs/2609.22143. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# Contextual Composition Operators on Discrete Spaces

This module formalizes Section 1 Eq. (2) and Section 3 (`sec:contextual_comp_op`,
`sec:cds`, Remark 1) of Afjal Chowdhury, James Chen, and Alan Edelman,
*Using Composition Operators to Linearize LLM Semantic Transformations* (`arXiv:2609.22143v1`),
under standard Lean axioms.

## Main Definitions and Results

* `discreteRnRatio`: the discrete Radon–Nikodym quotient
  `μ (L ⁻¹' {y}) / ν {y}` (`sec:contextual_comp_op`, Eq. (228)).
* `map_absolutelyContinuous_discrete_iff`: characterization of `Measure.map L μ ≪ ν` on
  discrete countable spaces (`sec:contextual_comp_op`, line 225).
* `rnDeriv_map_discrete_ae`: `ν`-almost-everywhere identification of `(Measure.map L μ).rnDeriv ν`
  with `discreteRnRatio μ ν L` (`sec:contextual_comp_op`, Eq. (228)).
* `compOpDomain` and `compOp_closable`: the maximal `L^2` domain of the pullback operator
  `f ↦ f ∘ L` and closedness of its graph (`sec:contextual_comp_op`, line 226).
* `dense_compOpDomain_iff` and `bounded_compOp_iff`: characterizations of dense definition and
  everywhere-definedness / boundedness via finiteness and essential boundedness of the discrete
  Radon–Nikodym ratio (`sec:contextual_comp_op`, line 230).
* `contextualCompOp` and `contextualCompOp_comp`: bounded contextual composition operators on
  `Lp ℝ 2` and contravariant functoriality `C_L ∘ C_M = C_{M ∘ L}` (Section 1 Eq. (2),
  Section 4 line 353).
* `memLp_two_of_bdd_of_isFiniteMeasure` and `not_memLp_two_const_one_count_list`: bounded
  observables on token sequences `List α` belong to `L^2(ρ)` for every finite measure `ρ`,
  whereas constant functions fail to belong to `L^2(Measure.count)` when `α` is nonempty
  (`sec:cds`, Remark 1, lines 238–240).
* `contextualCompOp_map_self_isometry` and `contextualCompOp_map_self_adjoint_comp_self`: when
  `ρ_y = Measure.map L ρ_x` for a probability distribution `ρ_x`, the discrete Radon–Nikodym
  ratio is bounded by `1` (and equals `1` on atoms of `ρ_y`), `C_L` is a linear isometry, and
  `C_L^* C_L = I` (`sec:cds`, line 241).
-/

public section

namespace Papers.arxiv_2609_22143

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Discrete Radon–Nikodym Ratio and Absolute Continuity (`sec:contextual_comp_op`) -/

/-- Any map out of a countable measurable space with measurable singletons is measurable. -/
theorem measurable_of_countable_singleton {X Y : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (L : X → Y) : Measurable L :=
  fun s _ ↦ (L ⁻¹' s).to_countable.measurableSet

/-- Discrete Radon–Nikodym ratio `μ (L ⁻¹' {y}) / ν {y}` of the pushforward measure `L_♯ μ`
with respect to `ν` at a point `y : Y` (Section 3, Eq. (228)). -/
@[expose] noncomputable def discreteRnRatio {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (L : X → Y) (y : Y) : ℝ≥0∞ :=
  μ (L ⁻¹' {y}) / ν {y}

/-- Unapplied definitional equation for `discreteRnRatio`. -/
theorem discreteRnRatio_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (L : X → Y) :
    discreteRnRatio μ ν L = fun y ↦ μ (L ⁻¹' {y}) / ν {y} := rfl

/-- Pointwise evaluation of `discreteRnRatio`. -/
@[simp]
theorem discreteRnRatio_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (L : X → Y) (y : Y) :
    discreteRnRatio μ ν L y = μ (L ⁻¹' {y}) / ν {y} := rfl

/-- On discrete countable spaces, the pushforward measure `Measure.map L μ` is absolutely
continuous with respect to `ν` if and only if `ν {y} = 0` implies `μ {x} = 0` whenever
`L x = y` (Section 3, line 225). -/
theorem map_absolutelyContinuous_discrete_iff {X Y : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) (ν : Measure Y) (L : X → Y) :
    Measure.map L μ ≪ ν ↔ ∀ y, ν {y} = 0 → ∀ x, L x = y → μ {x} = 0 := by
  have hL : Measurable L := measurable_of_countable_singleton L
  constructor
  · intro h_ac y hy x hx
    have hmap_y : (Measure.map L μ) {y} = 0 := h_ac hy
    rw [Measure.map_apply hL (measurableSet_singleton y)] at hmap_y
    have hsub : ({x} : Set X) ⊆ L ⁻¹' {y} := singleton_subset_iff.mpr hx
    exact le_antisymm ((measure_mono hsub).trans hmap_y.le) (zero_le)
  · intro h s hs
    have hto : ν (toMeasurable ν s) = 0 := by rwa [measure_toMeasurable]
    have hsub : Measure.map L μ s ≤ Measure.map L μ (toMeasurable ν s) :=
      measure_mono (subset_toMeasurable ν s)
    rw [Measure.map_apply hL (measurableSet_toMeasurable ν s)] at hsub
    have hunion : L ⁻¹' toMeasurable ν s = ⋃ x ∈ L ⁻¹' toMeasurable ν s, ({x} : Set X) :=
      (biUnion_of_singleton _).symm
    have hnull : μ (L ⁻¹' toMeasurable ν s) = 0 := by
      rw [hunion, measure_biUnion_null_iff (L ⁻¹' toMeasurable ν s).to_countable]
      intro x hx
      have hLx : ν {L x} = 0 := by
        refine le_antisymm ((measure_mono ?_).trans hto.le) (zero_le)
        exact singleton_subset_iff.mpr hx
      exact h (L x) hLx x rfl
    exact le_antisymm (hsub.trans hnull.le) (zero_le)

private lemma sigmaFinite_of_countable_singleton_ne_top {Y : Type*} [Countable Y]
    [MeasurableSpace Y] (ν : Measure Y) (hν : ∀ y, ν {y} ≠ ⊤) :
    SigmaFinite ν := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨⟨fun _ ↦ ∅, fun _ ↦ mem_univ _, fun _ ↦ by simp, ?_⟩⟩
    ext y
    exact False.elim (hY.false y)
  · obtain ⟨p, hp⟩ := exists_surjective_nat Y
    refine ⟨⟨fun n ↦ {p n}, fun _ ↦ mem_univ _, fun n ↦ (hν (p n)).lt_top, ?_⟩⟩
    ext y
    simp only [mem_iUnion, mem_singleton_iff, mem_univ, iff_true]
    obtain ⟨n, rfl⟩ := hp y
    exact ⟨n, rfl⟩

private lemma withDensity_discreteRnRatio_eq_map {X Y : Type*} [MeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) (ν : Measure Y) (L : X → Y) (hL : Measurable L)
    (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤) :
    ν.withDensity (discreteRnRatio μ ν L) = Measure.map L μ := by
  ext s hs
  have hs_union : s = ⋃ y ∈ s, ({y} : Set Y) := (biUnion_of_singleton s).symm
  have h_disj : s.PairwiseDisjoint (fun y ↦ ({y} : Set Y)) := by
    intro a _ b _ hab
    exact disjoint_singleton.mpr hab
  rw [hs_union,
    measure_biUnion s.to_countable h_disj (fun y _ ↦ measurableSet_singleton y),
    measure_biUnion s.to_countable h_disj (fun y _ ↦ measurableSet_singleton y)]
  refine tsum_congr fun y ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton (y : Y)),
    Measure.map_apply hL (measurableSet_singleton (y : Y)), lintegral_singleton]
  simp only [discreteRnRatio_apply]
  by_cases hy0 : ν {(y : Y)} = 0
  · have hmap0 : (Measure.map L μ) {(y : Y)} = 0 := h_ac hy0
    rw [Measure.map_apply hL (measurableSet_singleton (y : Y))] at hmap0
    simp [hy0, hmap0]
  · exact ENNReal.div_mul_cancel hy0 (hν_fin (y : Y))

/-- On discrete countable spaces with `Measure.map L μ ≪ ν` and `∀ y, ν {y} ≠ ⊤`, the
Radon–Nikodym derivative `(Measure.map L μ).rnDeriv ν` agrees `ν`-almost everywhere with
`discreteRnRatio μ ν L` (Section 3, Eq. (228)). -/
theorem rnDeriv_map_discrete_ae {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤) :
    (Measure.map L μ).rnDeriv ν =ᵐ[ν] discreteRnRatio μ ν L := by
  have : SigmaFinite ν := sigmaFinite_of_countable_singleton_ne_top ν hν_fin
  have hg_meas : Measurable (discreteRnRatio μ ν L) :=
    measurable_of_countable_singleton (discreteRnRatio μ ν L)
  have h_wd : ν.withDensity (discreteRnRatio μ ν L) = Measure.map L μ :=
    withDensity_discreteRnRatio_eq_map μ ν L hL h_ac hν_fin
  have : Measure.HaveLebesgueDecomposition (Measure.map L μ) ν :=
    ⟨⟨(0, discreteRnRatio μ ν L), hg_meas, Measure.MutuallySingular.zero_left, by simp [h_wd]⟩⟩
  have hrn_wd : ν.withDensity ((Measure.map L μ).rnDeriv ν) =
      ν.withDensity (discreteRnRatio μ ν L) := by
    rw [Measure.withDensity_rnDeriv_eq (Measure.map L μ) ν h_ac, h_wd]
  exact (withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv _ _).aemeasurable
    hg_meas.aemeasurable).mp hrn_wd

/-! ### Domain and Closability of the Composition Operator (`sec:contextual_comp_op`) -/

private lemma eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, (‖f x‖ₑ) ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]

private lemma eLpNorm_two_lt_top_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ < ⊤ ↔ ∫⁻ x, (‖f x‖ₑ) ^ 2 ∂μ < ⊤ := by
  rw [← eLpNorm_two_sq hf]
  refine ⟨fun h ↦ ENNReal.pow_lt_top h, fun h ↦ ?_⟩
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop] at h
  simp at h

private lemma eLpNorm_two_eq_of_sq_eq {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    rw [not_le] at hgt
    exact (ENNReal.pow_lt_pow_left (by norm_num) hgt).ne' h
  · by_contra hgt
    rw [not_le] at hgt
    exact (ENNReal.pow_lt_pow_left (by norm_num) hgt).ne h

private lemma coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx]
    rfl
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hx1, Pi.add_apply, hx2]

/-- Well-definedness on `ν`-equivalence classes: if `Measure.map L μ ≪ ν` and `L` is measurable,
then `f =ᵐ[ν] g` implies `(fun x ↦ f (L x)) =ᵐ[μ] (fun x ↦ g (L x))` (Section 3, line 223). -/
theorem compOp_well_defined_ae_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {L : X → Y} (hL : Measurable L)
    (h_ac : Measure.map L μ ≪ ν) {f g : Y → ℝ} (hfg : f =ᵐ[ν] g) :
    (fun x ↦ f (L x)) =ᵐ[μ] (fun x ↦ g (L x)) := by
  have hmap : f =ᵐ[Measure.map L μ] g := h_ac.ae_eq hfg
  rw [Filter.EventuallyEq, ae_iff] at hmap ⊢
  let s := toMeasurable (Measure.map L μ) {y | f y ≠ g y}
  have hs_meas : MeasurableSet s := measurableSet_toMeasurable _ _
  have hs_null : (Measure.map L μ) s = 0 := by
    rw [measure_toMeasurable]
    exact hmap
  have hsub : {x | f (L x) ≠ g (L x)} ⊆ L ⁻¹' s := fun x hx ↦ subset_toMeasurable _ _ hx
  refine le_antisymm ((measure_mono hsub).trans ?_) (zero_le)
  rw [← Measure.map_apply hL hs_meas, hs_null]

/-- Maximal domain of the composition operator `C_L : Lp ℝ 2 ν → Lp ℝ 2 μ`, consisting of
classes `f : Lp ℝ 2 ν` whose pullback `fun x ↦ f (L x)` belongs to `MemLp · 2 μ`
(Section 3, Eq. (221)). -/
@[expose] def compOpDomain {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (L : X → Y) (hL : Measurable L)
    (h_ac : Measure.map L μ ≪ ν) : Submodule ℝ (Lp ℝ 2 ν) where
  carrier := {f : Lp ℝ 2 ν | MemLp (fun x ↦ (f : Y → ℝ) (L x)) 2 μ}
  zero_mem' := by
    have h0 : (fun x ↦ ((0 : Lp ℝ 2 ν) : Y → ℝ) (L x)) =ᵐ[μ] (0 : X → ℝ) :=
      compOp_well_defined_ae_eq hL h_ac (Lp.coeFn_zero ℝ 2 ν)
    exact (MemLp.zero (p := 2) (μ := μ)).ae_eq h0.symm
  add_mem' {f g} hf hg := by
    have hadd : (fun x ↦ ((f + g : Lp ℝ 2 ν) : Y → ℝ) (L x)) =ᵐ[μ]
        (fun x ↦ (f : Y → ℝ) (L x) + (g : Y → ℝ) (L x)) :=
      compOp_well_defined_ae_eq hL h_ac (Lp.coeFn_add f g)
    exact (hf.add hg).ae_eq hadd.symm
  smul_mem' c {f} hf := by
    have hsmul : (fun x ↦ ((c • f : Lp ℝ 2 ν) : Y → ℝ) (L x)) =ᵐ[μ]
        (fun x ↦ c • (f : Y → ℝ) (L x)) :=
      compOp_well_defined_ae_eq hL h_ac (Lp.coeFn_smul c f)
    exact (hf.const_smul c).ae_eq hsmul.symm

/-- Definitional carrier equation for `compOpDomain`. -/
theorem compOpDomain_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (L : X → Y) (hL : Measurable L)
    (h_ac : Measure.map L μ ≪ ν) :
    (compOpDomain μ ν L hL h_ac : Set (Lp ℝ 2 ν)) =
      {f : Lp ℝ 2 ν | MemLp (fun x ↦ (f : Y → ℝ) (L x)) 2 μ} := rfl

/-- Membership characterization for `compOpDomain`. -/
@[simp]
theorem mem_compOpDomain_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (L : X → Y) (hL : Measurable L)
    (h_ac : Measure.map L μ ≪ ν) (f : Lp ℝ 2 ν) :
    f ∈ compOpDomain μ ν L hL h_ac ↔ MemLp (fun x ↦ (f : Y → ℝ) (L x)) 2 μ := Iff.rfl

/-- Closability of the composition operator: when `Measure.map L μ ≪ ν` and `L` is measurable,
the graph `{(f, g) : Lp ℝ 2 ν × Lp ℝ 2 μ | (g : X → ℝ) =ᵐ[μ] fun x ↦ f (L x)}` is closed in
`Lp ℝ 2 ν × Lp ℝ 2 μ` (Section 3, line 226). -/
theorem compOp_closable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (L : X → Y) (hL : Measurable L)
    (h_ac : Measure.map L μ ≪ ν) :
    IsClosed {p : Lp ℝ 2 ν × Lp ℝ 2 μ | (p.2 : X → ℝ) =ᵐ[μ] fun x ↦ (p.1 : Y → ℝ) (L x)} := by
  refine isSeqClosed_iff_isClosed.mp fun u p hu hp ↦ ?_
  have hp1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hp2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hp1).exists_seq_tendsto_ae
  have hp2_sub : Tendsto (fun k ↦ (u (φ k)).2) atTop (𝓝 p.2) :=
    hp2.comp hφ_mono.tendsto_atTop
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hp2_sub).exists_seq_tendsto_ae
  have h_eq_all : ∀ᵐ x ∂μ, ∀ j,
      ((u (φ (ψ j))).2 : X → ℝ) x = ((u (φ (ψ j))).1 : Y → ℝ) (L x) :=
    ae_all_iff.mpr fun j ↦ hu (φ (ψ j))
  classical
  let χ : Y → ℝ := fun y ↦
    if Tendsto (fun k ↦ ((u (φ k)).1 : Y → ℝ) y) atTop (𝓝 ((p.1 : Y → ℝ) y)) then 1 else 0
  have hχ_ν : χ =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hφ_ae] with y hy
    simp [χ, hy]
  have hχ_μ : (fun x ↦ χ (L x)) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    compOp_well_defined_ae_eq hL h_ac hχ_ν
  filter_upwards [h_eq_all, hψ_ae, hχ_μ] with x hx_eq hx_ψ hx_χ
  have h_tend1_full : Tendsto (fun k ↦ ((u (φ k)).1 : Y → ℝ) (L x)) atTop
      (𝓝 ((p.1 : Y → ℝ) (L x))) := by
    by_contra h_not
    have : χ (L x) = 0 := by simp [χ, h_not]
    rw [hx_χ] at this
    norm_num at this
  have h_tend1 : Tendsto (fun j ↦ ((u (φ (ψ j))).1 : Y → ℝ) (L x)) atTop
      (𝓝 ((p.1 : Y → ℝ) (L x))) :=
    h_tend1_full.comp hψ_mono.tendsto_atTop
  have h_tend2 : Tendsto (fun j ↦ ((u (φ (ψ j))).1 : Y → ℝ) (L x)) atTop
      (𝓝 ((p.2 : X → ℝ) x)) := by
    simpa [hx_eq] using hx_ψ
  exact tendsto_nhds_unique h_tend2 h_tend1

/-! ### Dense Definition and Boundedness Criteria (`sec:contextual_comp_op`, line 230) -/

private noncomputable def singletonLp {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) (hν_fin : ∀ y, ν {y} ≠ ⊤) (y : Y) : Lp ℝ 2 ν :=
  indicatorConstLp 2 (measurableSet_singleton y) (hν_fin y) (1 : ℝ)

private lemma singletonLp_coeFn {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) (hν_fin : ∀ y, ν {y} ≠ ⊤) (y : Y) :
    ((singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) =ᵐ[ν]
      ({y} : Set Y).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

private lemma singletonLp_mem_compOpDomain_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν)
    (hν_pos : ∀ y, 0 < ν {y}) (hν_fin : ∀ y, ν {y} ≠ ⊤) (y : Y) :
    singletonLp ν hν_fin y ∈ compOpDomain μ ν L hL h_ac ↔ discreteRnRatio μ ν L y < ⊤ := by
  rw [mem_compOpDomain_iff]
  have h_pull : (fun x ↦ ((singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) (L x)) =ᵐ[μ]
      (L ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) := by
    refine (compOp_well_defined_ae_eq hL h_ac (singletonLp_coeFn ν hν_fin y)).trans
      (EventuallyEq.of_eq ?_)
    ext x
    by_cases hx : L x = y <;> simp [hx]
  rw [memLp_congr_ae h_pull]
  have h_ind : MemLp ((L ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) 2 μ ↔ μ (L ⁻¹' {y}) ≠ ⊤ := by
    constructor
    · intro hm
      by_contra htop
      have h_eq : eLpNorm ((L ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) 2 μ = ⊤ := by
        rw [eLpNorm_indicator_const (p := 2) (hL (measurableSet_singleton y)).nullMeasurableSet
          (by norm_num) (by norm_num), htop]
        norm_num
      exact hm.eLpNorm_ne_top h_eq
    · intro hne
      exact memLp_indicator_const 2 (hL (measurableSet_singleton y)).nullMeasurableSet
        (1 : ℝ) (Or.inr hne)
  rw [h_ind, discreteRnRatio_apply]
  refine ⟨fun hne ↦ ENNReal.div_lt_top hne (hν_pos y).ne', fun hlt ↦ ?_⟩
  have hmul : (μ (L ⁻¹' {y}) / ν {y}) * ν {y} < ⊤ := ENNReal.mul_lt_top hlt (hν_fin y).lt_top
  rw [ENNReal.div_mul_cancel (hν_pos y).ne' (hν_fin y)] at hmul
  exact hmul.ne

/-- On discrete countable spaces with `0 < ν {y} < ⊤` for all `y : Y`, the composition operator
`C_L` is densely defined if and only if `discreteRnRatio μ ν L y < ⊤` for every `y : Y`
(Section 3, line 230). -/
theorem dense_compOpDomain_iff {X Y : Type*} [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace X] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν)
    (hν_pos : ∀ y, 0 < ν {y}) (hν_fin : ∀ y, ν {y} ≠ ⊤) :
    (compOpDomain μ ν L hL h_ac).topologicalClosure = ⊤ ↔
      ∀ y, discreteRnRatio μ ν L y < ⊤ := by
  let D := compOpDomain μ ν L hL h_ac
  constructor
  · intro hdense y
    rw [← singletonLp_mem_compOpDomain_iff μ ν L hL h_ac hν_pos hν_fin y]
    have he_mem : singletonLp ν hν_fin y ∈ (D : Set (Lp ℝ 2 ν)) := by
      have hcl : singletonLp ν hν_fin y ∈ closure (D : Set (Lp ℝ 2 ν)) := by
        change singletonLp ν hν_fin y ∈ D.topologicalClosure
        rw [hdense]
        exact Submodule.mem_top
      rw [Metric.mem_closure_iff] at hcl
      let c : ℝ≥0∞ := ν {y}
      have hc_pos : 0 < c := hν_pos y
      have hc_fin : c ≠ ⊤ := hν_fin y
      have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_fin
      let δ : ℝ := Real.sqrt c.toReal / 2
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨g, hgD, hg_dist⟩ := hcl δ hδ_pos
      rw [dist_comm, dist_eq_norm, Lp.norm_def] at hg_dist
      have he_at_y : ((singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) y = 1 := by
        by_contra hne
        have h_coe := singletonLp_coeFn ν hν_fin y
        rw [Filter.EventuallyEq, ae_iff] at h_coe
        have hsub : ({y} : Set Y) ⊆ {z | ((singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) z ≠
            ({y} : Set Y).indicator (fun _ ↦ (1 : ℝ)) z} := by
          intro z hz
          rw [mem_singleton_iff] at hz
          subst hz
          simpa using hne
        exact hc_pos.ne' (le_antisymm ((measure_mono hsub).trans h_coe.le) (zero_le))
      have h_enorm_sq : ENNReal.ofReal (|(g : Y → ℝ) y - 1|) ^ 2 * c ≤
          eLpNorm (g - singletonLp ν hν_fin y) 2 ν ^ 2 := by
        rw [eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
        have h_set : ∫⁻ z in ({y} : Set Y),
            (‖((g - singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) z‖ₑ) ^ 2 ∂ν ≤
            ∫⁻ z, (‖((g - singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) z‖ₑ) ^ 2 ∂ν :=
          setLIntegral_le_lintegral _ _
        rw [lintegral_singleton] at h_set
        have h_sub_at_y : ((g - singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) y =
            (g : Y → ℝ) y - 1 := by
          by_contra hne
          have h_coe : ((g - singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) =ᵐ[ν]
              (g : Y → ℝ) - (singletonLp ν hν_fin y : Lp ℝ 2 ν) := Lp.coeFn_sub g _
          rw [Filter.EventuallyEq, ae_iff] at h_coe
          have hsub : ({y} : Set Y) ⊆ {z |
              ((g - singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) z ≠
                ((g : Y → ℝ) - (singletonLp ν hν_fin y : Lp ℝ 2 ν)) z} := by
            intro z hz
            rw [mem_singleton_iff] at hz
            subst hz
            simpa [he_at_y] using hne
          exact hc_pos.ne' (le_antisymm ((measure_mono hsub).trans h_coe.le) (zero_le))
        rw [h_sub_at_y] at h_set
        simpa [Real.eNorm_eq_ofReal_abs, c] using h_set
      have h_enorm_lt : eLpNorm (g - singletonLp ν hν_fin y) 2 ν < ENNReal.ofReal δ := by
        have h_ne_top : eLpNorm (g - singletonLp ν hν_fin y) 2 ν ≠ ⊤ :=
          (Lp.memLp _).eLpNorm_ne_top
        exact (ENNReal.toReal_lt_toReal h_ne_top ENNReal.ofReal_ne_top).mp
          (by simpa [ENNReal.toReal_ofReal hδ_pos.le] using hg_dist)
      have h_sq_lt : ENNReal.ofReal (|(g : Y → ℝ) y - 1|) ^ 2 * c < ENNReal.ofReal δ ^ 2 :=
        h_enorm_sq.trans_lt (ENNReal.pow_lt_pow_left (by norm_num) h_enorm_lt)
      have h_delta_sq : ENNReal.ofReal δ ^ 2 = c / 4 := by
        rw [← ENNReal.ofReal_pow hδ_pos.le]
        have hδ2 : δ ^ 2 = c.toReal / 4 := by
          simp only [δ]
          rw [div_pow, Real.sq_sqrt hc_real_pos.le]
          ring
        rw [hδ2, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hc_fin]
        norm_num
      rw [h_delta_sq] at h_sq_lt
      have h_abs_ge : (1 / 2 : ℝ) ≤ |(g : Y → ℝ) y| := by
        have h_le_quarter : ENNReal.ofReal (|(g : Y → ℝ) y - 1|) ^ 2 ≤ 1 / 4 := by
          refine (ENNReal.mul_le_mul_iff_right hc_pos.ne' hc_fin).mp ?_
          calc
            c * ENNReal.ofReal (|(g : Y → ℝ) y - 1|) ^ 2 =
                ENNReal.ofReal (|(g : Y → ℝ) y - 1|) ^ 2 * c := mul_comm _ _
            _ ≤ c / 4 := h_sq_lt.le
            _ = c * (1 / 4 : ℝ≥0∞) := by rw [div_eq_mul_inv, one_div]
        have h_real_sq : |(g : Y → ℝ) y - 1| ^ 2 ≤ 1 / 4 := by
          rw [← ENNReal.ofReal_pow (abs_nonneg _), one_div,
            ← ENNReal.ofReal_ofNat (n := 4),
            ← ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h_le_quarter
          linarith
        have h_diff_le : |(g : Y → ℝ) y - 1| ≤ 1 / 2 := by
          nlinarith [abs_nonneg ((g : Y → ℝ) y - 1)]
        have h_tri : (1 : ℝ) - |(g : Y → ℝ) y| ≤ |(g : Y → ℝ) y - 1| := by
          simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (1 : ℝ) ((g : Y → ℝ) y)
        linarith
      have hg_mem : MemLp (fun x ↦ (g : Y → ℝ) (L x)) 2 μ := hgD
      have h_lint_lt : ∫⁻ x, (‖(g : Y → ℝ) (L x)‖ₑ) ^ 2 ∂μ < ⊤ :=
        (eLpNorm_two_lt_top_iff hg_mem.aestronglyMeasurable).mp hg_mem.eLpNorm_lt_top
      have h_lower : ENNReal.ofReal (1 / 2 : ℝ) ^ 2 * μ (L ⁻¹' {y}) ≤
          ∫⁻ x, (‖(g : Y → ℝ) (L x)‖ₑ) ^ 2 ∂μ := by
        calc
          ENNReal.ofReal (1 / 2 : ℝ) ^ 2 * μ (L ⁻¹' {y})
              = ∫⁻ _ in L ⁻¹' {y}, ENNReal.ofReal (1 / 2 : ℝ) ^ 2 ∂μ := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ x in L ⁻¹' {y}, (‖(g : Y → ℝ) (L x)‖ₑ) ^ 2 ∂μ := by
                refine setLIntegral_mono' (hL (measurableSet_singleton y)) fun x hx ↦ ?_
                rw [mem_preimage, mem_singleton_iff] at hx
                rw [hx, Real.eNorm_eq_ofReal_abs]
                exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal h_abs_ge) 2
          _ ≤ ∫⁻ x, (‖(g : Y → ℝ) (L x)‖ₑ) ^ 2 ∂μ := setLIntegral_le_lintegral _ _
      have h_mu_lt : μ (L ⁻¹' {y}) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top (by norm_num)] at h_lower
        exact not_lt_of_ge h_lower h_lint_lt
      change singletonLp ν hν_fin y ∈ D
      rw [singletonLp_mem_compOpDomain_iff μ ν L hL h_ac hν_pos hν_fin y,
        discreteRnRatio_apply]
      exact ENNReal.div_lt_top h_mu_lt.ne hc_pos.ne'
    exact he_mem
  · intro h_all_lt
    classical
    have he_all : ∀ y : Y, singletonLp ν hν_fin y ∈ D := fun y ↦
      (singletonLp_mem_compOpDomain_iff μ ν L hL h_ac hν_pos hν_fin y).mpr (h_all_lt y)
    rw [eq_top_iff]
    intro f _
    change f ∈ closure (D : Set (Lp ℝ 2 ν))
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases isEmpty_or_nonempty Y with hY | hY
    · have hf0 : f = 0 :=
        Lp.ext_iff.mpr (Filter.Eventually.of_forall fun y ↦ False.elim (hY.false y))
      rw [hf0]
      exact ⟨0, D.zero_mem, by simpa using hε⟩
    · obtain ⟨p, hp⟩ := exists_surjective_nat Y
      let S : ℕ → Finset Y := fun N ↦ (Finset.range N).image p
      let fN : ℕ → Lp ℝ 2 ν := fun N ↦ ∑ y ∈ S N, ((f : Y → ℝ) y) • singletonLp ν hν_fin y
      have hfN_mem : ∀ N, fN N ∈ D := fun N ↦
        D.sum_mem fun y _ ↦ D.smul_mem _ (he_all y)
      have hfN_ae : ∀ N, (fN N : Y → ℝ) =ᵐ[ν] (S N : Set Y).indicator (f : Y → ℝ) := by
        intro N
        have h_sum := coeFn_finset_sum (S N) (fun y ↦ ((f : Y → ℝ) y) • singletonLp ν hν_fin y)
        refine h_sum.trans ?_
        have h_term : ∀ y ∈ S N,
            ((((f : Y → ℝ) y) • singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) =ᵐ[ν]
            fun z ↦ ({y} : Set Y).indicator (fun _ ↦ (f : Y → ℝ) y) z := by
          intro y _
          refine (Lp.coeFn_smul _ _).trans ?_
          filter_upwards [singletonLp_coeFn ν hν_fin y] with z hz
          rw [Pi.smul_apply, smul_eq_mul, hz]
          simp [Set.indicator]
        have h_fin_ae : ∀ᵐ z ∂ν, ∀ y ∈ S N,
            ((((f : Y → ℝ) y) • singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) z =
            ({y} : Set Y).indicator (fun _ ↦ (f : Y → ℝ) y) z :=
          (ae_ball_iff (S N).countable_toSet).mpr h_term
        filter_upwards [h_fin_ae] with z hz
        rw [Finset.sum_congr rfl hz]
        by_cases hzS : z ∈ S N
        · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hzS),
            Finset.sum_eq_single z (fun y _ hyz ↦ by simp [Ne.symm hyz])
              (fun hnz ↦ False.elim (hnz hzS))]
          simp
        · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hzS), Finset.sum_eq_zero]
          intro y hy
          have hyz : y ≠ z := fun h ↦ hzS (h ▸ hy)
          simp [hyz]
      let g : ℕ → Y → ℝ≥0∞ := fun N z ↦
        (S N : Set Y)ᶜ.indicator (fun w ↦ (‖(f : Y → ℝ) w‖ₑ) ^ 2) z
      have hg_meas : ∀ N, AEMeasurable (g N) ν := by
        intro N
        have hSc : MeasurableSet (S N : Set Y)ᶜ :=
          (show MeasurableSet (S N : Set Y) from Finset.measurableSet _).compl
        exact ((Lp.memLp f).aestronglyMeasurable.eNorm.pow_const 2).indicator hSc
      have hg_anti : Antitone g := by
        intro M N hMN z
        simp only [g]
        by_cases hzN : z ∈ (S N : Set Y)
        · rw [Set.indicator_of_notMem (notMem_compl_iff.mpr hzN)]
          exact zero_le
        · have hsub : S M ⊆ S N := Finset.image_subset_image (Finset.range_mono hMN)
          have hzM : z ∉ (S M : Set Y) := fun h ↦
            hzN (Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp h)))
          rw [Set.indicator_of_mem (mem_compl hzN), Set.indicator_of_mem (mem_compl hzM)]
      have hg_fin : ∫⁻ z, g 0 z ∂ν ≠ ⊤ := by
        have h0_le : ∫⁻ z, g 0 z ∂ν ≤ ∫⁻ z, (‖(f : Y → ℝ) z‖ₑ) ^ 2 ∂ν :=
          lintegral_mono fun z ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) _
        have hf_lt : ∫⁻ z, (‖(f : Y → ℝ) z‖ₑ) ^ 2 ∂ν < ⊤ :=
          (eLpNorm_two_lt_top_iff (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f).eLpNorm_lt_top
        exact (h0_le.trans_lt hf_lt).ne
      have hg_inf_zero : (fun z ↦ ⨅ N, g N z) = 0 := by
        ext z
        obtain ⟨n, rfl⟩ := hp z
        have hmem : p n ∈ (S (n + 1) : Set Y) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_self n)))
        have hzero : g (n + 1) (p n) = 0 :=
          Set.indicator_of_notMem (notMem_compl_iff.mpr hmem) _
        exact le_antisymm ((iInf_le (fun N ↦ g N (p n)) (n + 1)).trans hzero.le) (zero_le)
      have h_iInf : (⨅ N, ∫⁻ z, g N z ∂ν) = 0 := by
        rw [← lintegral_iInf' hg_meas (Filter.Eventually.of_forall fun z M N hMN ↦ hg_anti hMN z)
          hg_fin, hg_inf_zero]
        exact lintegral_zero
      have h_tend_int : Tendsto (fun N ↦ ∫⁻ z, g N z ∂ν) atTop (𝓝 0) :=
        tendsto_atTop_iInf (fun M N hMN ↦ lintegral_mono (hg_anti hMN)) |>.trans (by rw [h_iInf])
      have h_eq_int : ∀ N, eLpNorm (fN N - f) 2 ν ^ 2 = ∫⁻ z, g N z ∂ν := by
        intro N
        rw [eLpNorm_congr_ae (Lp.coeFn_sub (fN N) f),
          eLpNorm_two_sq ((Lp.aestronglyMeasurable (fN N)).sub (Lp.aestronglyMeasurable f))]
        refine lintegral_congr_ae ?_
        filter_upwards [hfN_ae N] with z hz
        simp only [Pi.sub_apply]
        rw [hz]
        by_cases hzS : z ∈ (S N : Set Y)
        · simp [g, hzS]
        · simp [g, hzS, Real.eNorm_eq_ofReal_abs]
      have h_ev_lt : ∀ᶠ N in atTop, ∫⁻ z, g N z ∂ν < ENNReal.ofReal (ε ^ 2) :=
        h_tend_int.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)))
      obtain ⟨N, hN⟩ := h_ev_lt.exists
      refine ⟨fN N, hfN_mem N, ?_⟩
      rw [dist_comm, dist_eq_norm, Lp.norm_def]
      rw [← h_eq_int N] at hN
      have h_ne_top : eLpNorm (fN N - f) 2 ν ≠ ⊤ := (Lp.memLp _).eLpNorm_ne_top
      have h_lt_eps : eLpNorm (fN N - f) 2 ν < ENNReal.ofReal ε := by
        by_contra hge
        rw [not_lt] at hge
        have hsq : ENNReal.ofReal ε ^ 2 ≤ eLpNorm (fN N - f) 2 ν ^ 2 :=
          pow_le_pow_left' hge 2
        rw [← ENNReal.ofReal_pow hε.le] at hsq
        exact not_lt_of_ge hsq hN
      have h_toReal := (ENNReal.toReal_lt_toReal h_ne_top ENNReal.ofReal_ne_top).mpr h_lt_eps
      rwa [ENNReal.toReal_ofReal hε.le] at h_toReal

/-! ### Boundedness Criterion and Contextual Composition Operator (`sec:contextual_comp_op`) -/

private lemma eLpNorm_pullback_le_of_rnRatio_le {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤)
    {C : ℝ≥0} (hC : ∀ y, discreteRnRatio μ ν L y ≤ C) (f : Lp ℝ 2 ν) :
    eLpNorm (fun x ↦ (f : Y → ℝ) (L x)) 2 μ ≤ ENNReal.ofReal (Real.sqrt C) * eLpNorm f 2 ν := by
  obtain ⟨g, hg_meas, hfg⟩ := (Lp.memLp f).aestronglyMeasurable
  have h_pull : (fun x ↦ (f : Y → ℝ) (L x)) =ᵐ[μ] g ∘ L :=
    compOp_well_defined_ae_eq hL h_ac hfg
  rw [eLpNorm_congr_ae h_pull, eLpNorm_congr_ae hfg]
  have h_map_int : ∫⁻ x, (‖g (L x)‖ₑ) ^ 2 ∂μ = ∫⁻ y, (‖g y‖ₑ) ^ 2 ∂(Measure.map L μ) :=
    (lintegral_map (hg_meas.measurable.eNorm.pow_const 2) hL).symm
  have h_rn_meas : Measurable (discreteRnRatio μ ν L) :=
    measurable_of_countable_singleton (discreteRnRatio μ ν L)
  have h_mul_le : ∫⁻ x, (‖g (L x)‖ₑ) ^ 2 ∂μ ≤ (C : ℝ≥0∞) * ∫⁻ y, (‖g y‖ₑ) ^ 2 ∂ν := by
    rw [h_map_int, ← withDensity_discreteRnRatio_eq_map μ ν L hL h_ac hν_fin,
      lintegral_withDensity_eq_lintegral_mul ν h_rn_meas (hg_meas.measurable.eNorm.pow_const 2),
      ← lintegral_const_mul _ (hg_meas.measurable.eNorm.pow_const 2)]
    refine lintegral_mono fun y ↦ ?_
    simp only [Pi.mul_apply]
    exact mul_le_mul_of_nonneg_right (hC y) (zero_le)
  have h_sq_le : eLpNorm (g ∘ L) 2 μ ^ 2 ≤ (ENNReal.ofReal (Real.sqrt C) * eLpNorm g 2 ν) ^ 2 := by
    rw [eLpNorm_two_sq (hg_meas.comp_measurable hL).aestronglyMeasurable, mul_pow,
      eLpNorm_two_sq hg_meas.aestronglyMeasurable, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact h_mul_le
  by_contra hgt
  rw [not_le] at hgt
  exact not_lt_of_ge h_sq_le (ENNReal.pow_lt_pow_left (by norm_num) hgt)

private lemma memLp_pullback_of_rnRatio_le {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤)
    {C : ℝ≥0} (hC : ∀ y, discreteRnRatio μ ν L y ≤ C) (f : Lp ℝ 2 ν) :
    MemLp (fun x ↦ (f : Y → ℝ) (L x)) 2 μ := by
  obtain ⟨g, hg_meas, hfg⟩ := (Lp.memLp f).aestronglyMeasurable
  have h_le := eLpNorm_pullback_le_of_rnRatio_le μ ν L hL h_ac hν_fin hC f
  exact memLp_iff.mpr
    (h_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top))

/-- Everywhere-definedness / boundedness criterion: on discrete countable spaces with
`Measure.map L μ ≪ ν` and `∀ y, ν {y} ≠ ⊤`, `f ↦ f ∘ L` maps all of `Lp ℝ 2 ν` into
`MemLp · 2 μ` if and only if `discreteRnRatio μ ν L` is uniformly bounded
(Section 3, line 230). -/
theorem bounded_compOp_iff {X Y : Type*} [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace X] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤) :
    (∀ f : Lp ℝ 2 ν, MemLp (fun x ↦ (f : Y → ℝ) (L x)) 2 μ) ↔
      ∃ C : ℝ≥0, ∀ y, discreteRnRatio μ ν L y ≤ C := by
  constructor
  · intro hall
    classical
    by_contra! h_unbdd
    have h_fin_ratio : ∀ y : Y, discreteRnRatio μ ν L y < ⊤ := by
      intro y
      by_cases hy0 : ν {y} = 0
      · have hmap0 : (Measure.map L μ) {y} = 0 := h_ac hy0
        rw [Measure.map_apply hL (measurableSet_singleton y)] at hmap0
        simp [discreteRnRatio_apply, hmap0]
      · have h_e := hall (singletonLp ν hν_fin y)
        have h_pull : (fun x ↦ ((singletonLp ν hν_fin y : Lp ℝ 2 ν) : Y → ℝ) (L x)) =ᵐ[μ]
            (L ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) := by
          refine (compOp_well_defined_ae_eq hL h_ac (singletonLp_coeFn ν hν_fin y)).trans
            (EventuallyEq.of_eq ?_)
          ext x
          by_cases hx : L x = y <;> simp [hx]
        have h_ind := h_e.ae_eq h_pull
        have h_mu_ne_top : μ (L ⁻¹' {y}) ≠ ⊤ := by
          by_contra htop
          have h_eq : eLpNorm ((L ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) 2 μ = ⊤ := by
            rw [eLpNorm_indicator_const (p := 2) (hL (measurableSet_singleton y)).nullMeasurableSet
              (by norm_num) (by norm_num), htop]
            norm_num
          exact h_ind.eLpNorm_ne_top h_eq
        exact ENNReal.div_lt_top h_mu_ne_top hy0
    have h_step : ∀ (S : Finset Y) (B : ℝ≥0),
        ∃ y : Y, y ∉ S ∧ (B : ℝ≥0∞) < discreteRnRatio μ ν L y := by
      intro S B
      let M : ℝ≥0 := B + ∑ y ∈ S, (discreteRnRatio μ ν L y).toNNReal
      obtain ⟨y, hy⟩ := h_unbdd M
      refine ⟨y, ?_, (ENNReal.coe_le_coe.mpr le_self_add).trans_lt hy⟩
      intro hyS
      have h_le_sum : (discreteRnRatio μ ν L y).toNNReal ≤
          ∑ w ∈ S, (discreteRnRatio μ ν L w).toNNReal :=
        Finset.single_le_sum (f := fun w ↦ (discreteRnRatio μ ν L w).toNNReal)
          (fun _ _ ↦ zero_le) hyS
      have h_le_M : discreteRnRatio μ ν L y ≤ M := by
        rw [← ENNReal.coe_toNNReal (h_fin_ratio y).ne]
        exact ENNReal.coe_le_coe.mpr (h_le_sum.trans le_add_self)
      exact not_lt_of_ge h_le_M hy
    let pick : ℕ → Finset Y :=
      Nat.rec ∅ fun n S ↦
        insert (Classical.choose (h_step S ⟨(n + 1 : ℝ) * (4 : ℝ) ^ n, by positivity⟩)) S
    let seq : ℕ → Y := fun n ↦
      Classical.choose (h_step (pick n) ⟨(n + 1 : ℝ) * (4 : ℝ) ^ n, by positivity⟩)
    have h_seq_not_mem : ∀ n, seq n ∉ pick n := fun n ↦
      (Classical.choose_spec (h_step (pick n) _)).1
    have h_seq_gt : ∀ n : ℕ,
        ENNReal.ofReal ((n + 1 : ℝ) * (4 : ℝ) ^ n) < discreteRnRatio μ ν L (seq n) := by
      intro n
      have hspec := (Classical.choose_spec
        (h_step (pick n) ⟨(n + 1 : ℝ) * (4 : ℝ) ^ n, by positivity⟩)).2
      rwa [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    have h_mem_pick : ∀ {m n : ℕ}, m < n → seq m ∈ pick n := by
      intro m n hmn
      induction n with
      | zero => omega
      | succ n ih =>
        change seq m ∈ insert (seq n) (pick n)
        rw [Finset.mem_insert]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
        · exact Or.inr (ih hlt)
        · exact Or.inl rfl
    have h_seq_inj : Function.Injective seq := by
      intro m n hmn
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h_seq_not_mem n (hmn ▸ h_mem_pick hlt)
      · exact h_seq_not_mem m (hmn.symm ▸ h_mem_pick hgt)
    have h_nu_pos : ∀ n, 0 < ν {seq n} := by
      intro n
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      have hmap0 : (Measure.map L μ) {seq n} = 0 := h_ac h0
      rw [Measure.map_apply hL (measurableSet_singleton _)] at hmap0
      have hgt := h_seq_gt n
      simp [discreteRnRatio_apply, hmap0] at hgt
    let a : ℕ → ℝ := fun n ↦ 1 / ((2 : ℝ) ^ n * Real.sqrt (ν {seq n}).toReal)
    let φ : Y → ℝ := fun z ↦ ∑' n : ℕ, if z = seq n then a n else 0
    have hφ_seq : ∀ n : ℕ, φ (seq n) = a n := by
      intro n
      simp only [φ]
      rw [tsum_eq_single n]
      · simp
      · intro m hm
        simp [h_seq_inj.ne hm.symm]
    have hφ_outside : ∀ z : Y, (∀ n, z ≠ seq n) → φ z = 0 := by
      intro z hz
      simp [φ, hz]
    have hφ_meas : Measurable φ := measurable_of_countable_singleton φ
    have h_int_nu : ∫⁻ z, (‖φ z‖ₑ) ^ 2 ∂ν < ⊤ := by
      have h_supp : (fun z ↦ (‖φ z‖ₑ) ^ 2) =
          (⋃ n : ℕ, ({seq n} : Set Y)).indicator (fun z ↦ (‖φ z‖ₑ) ^ 2) := by
        ext z
        by_cases hz : ∃ n, z = seq n
        · obtain ⟨n, rfl⟩ := hz
          exact (Set.indicator_of_mem (mem_iUnion.mpr ⟨n, mem_singleton (seq n)⟩)
            (fun w ↦ (‖φ w‖ₑ) ^ 2)).symm
        · push Not at hz
          have hz_not_mem : z ∉ ⋃ n : ℕ, ({seq n} : Set Y) := by
            simp only [mem_iUnion, mem_singleton_iff, not_exists]
            intro n h
            exact hz n h
          rw [Set.indicator_of_notMem hz_not_mem, hφ_outside z hz]
          simp
      rw [h_supp, lintegral_indicator (MeasurableSet.iUnion fun n ↦ measurableSet_singleton _),
        lintegral_iUnion (fun n ↦ measurableSet_singleton _)
          (fun m n hmn ↦ disjoint_singleton.mpr (h_seq_inj.ne hmn))]
      have h_term_nu : ∀ n : ℕ,
          ∫⁻ z in ({seq n} : Set Y), (‖φ z‖ₑ) ^ 2 ∂ν = ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
        intro n
        rw [lintegral_singleton, hφ_seq n, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _)]
        have ha_pos : 0 < a n := by
          have hsq : 0 < Real.sqrt (ν {seq n}).toReal :=
            Real.sqrt_pos.mpr (ENNReal.toReal_pos (h_nu_pos n).ne' (hν_fin (seq n)))
          simp only [a]
          positivity
        rw [abs_of_pos ha_pos]
        have h_a_sq : a n ^ 2 * (ν {seq n}).toReal = (1 / 4 : ℝ) ^ n := by
          simp only [a]
          rw [div_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
          have hne : (ν {seq n}).toReal ≠ 0 :=
            (ENNReal.toReal_pos (h_nu_pos n).ne' (hν_fin (seq n))).ne'
          have h4 : ((4 : ℝ)) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          rw [one_div_pow, h4]
          field_simp [hne]
        rw [← ENNReal.ofReal_toReal (hν_fin (seq n)),
          ← ENNReal.ofReal_mul (sq_nonneg (a n)), h_a_sq]
      simp_rw [h_term_nu]
      have h_sum : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) h_sum]
      exact ENNReal.ofReal_lt_top
    have hφ_memLp : MemLp φ 2 ν :=
      memLp_iff.mpr ((eLpNorm_two_lt_top_iff hφ_meas.aestronglyMeasurable).mpr h_int_nu)
    let f : Lp ℝ 2 ν := hφ_memLp.toLp φ
    have hf_pull : MemLp (fun x ↦ (f : Y → ℝ) (L x)) 2 μ := hall f
    have hφ_pull : MemLp (φ ∘ L) 2 μ :=
      hf_pull.ae_eq (compOp_well_defined_ae_eq hL h_ac (MemLp.coeFn_toLp hφ_memLp))
    have h_int_mu : ∫⁻ x, (‖φ (L x)‖ₑ) ^ 2 ∂μ < ⊤ :=
      (eLpNorm_two_lt_top_iff hφ_pull.aestronglyMeasurable).mp hφ_pull.eLpNorm_lt_top
    have h_disj_pre : Pairwise (fun m n : ℕ ↦ Disjoint (L ⁻¹' {seq m}) (L ⁻¹' {seq n})) :=
      fun m n hmn ↦ Disjoint.preimage L (disjoint_singleton.mpr (h_seq_inj.ne hmn))
    have h_sum_ge : ∑' n : ℕ, ENNReal.ofReal (n + 1 : ℝ) ≤ ∫⁻ x, (‖φ (L x)‖ₑ) ^ 2 ∂μ := by
      calc
        ∑' n : ℕ, ENNReal.ofReal (n + 1 : ℝ)
            ≤ ∑' n : ℕ, ∫⁻ x in L ⁻¹' {seq n}, (‖φ (L x)‖ₑ) ^ 2 ∂μ := by
              refine tsum_le_tsum fun n ↦ ?_
              have h_const : ∫⁻ x in L ⁻¹' {seq n}, (‖φ (L x)‖ₑ) ^ 2 ∂μ =
                  (‖a n‖ₑ) ^ 2 * μ (L ⁻¹' {seq n}) := by
                rw [← setLIntegral_const]
                refine setLIntegral_congr_fun (hL (measurableSet_singleton _)) fun x hx ↦ ?_
                rw [mem_preimage, mem_singleton_iff] at hx
                rw [hx, hφ_seq n]
              rw [h_const]
              have ha_pos : 0 < a n := by
                have hsq : 0 < Real.sqrt (ν {seq n}).toReal :=
                  Real.sqrt_pos.mpr (ENNReal.toReal_pos (h_nu_pos n).ne' (hν_fin (seq n)))
                simp only [a]
                positivity
              rw [Real.eNorm_eq_ofReal_abs, abs_of_pos ha_pos, ← ENNReal.ofReal_pow ha_pos.le]
              have h_a_sq : a n ^ 2 = 1 / ((4 : ℝ) ^ n * (ν {seq n}).toReal) := by
                simp only [a]
                have h4 : ((4 : ℝ)) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
                  rw [← pow_mul, mul_comm, pow_mul]
                  norm_num
                rw [div_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, h4]
                ring
              rw [h_a_sq]
              have h_nu_real_pos : 0 < (ν {seq n}).toReal :=
                ENNReal.toReal_pos (h_nu_pos n).ne' (hν_fin (seq n))
              have h_4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
              rw [ENNReal.ofReal_div_of_pos (mul_pos h_4n_pos h_nu_real_pos),
                ENNReal.ofReal_one, ENNReal.ofReal_mul h_4n_pos.le,
                ENNReal.ofReal_toReal (hν_fin (seq n)), one_div,
                ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr h_4n_pos).ne')
                  (Or.inl ENNReal.ofReal_ne_top),
                mul_comm _ (ν {seq n})⁻¹, mul_assoc, mul_comm, mul_assoc,
                ← div_eq_mul_inv, mul_comm]
              change ENNReal.ofReal (n + 1 : ℝ) ≤
                discreteRnRatio μ ν L (seq n) * (ENNReal.ofReal ((4 : ℝ) ^ n))⁻¹
              have h_gt_n : ENNReal.ofReal (n + 1 : ℝ) * ENNReal.ofReal ((4 : ℝ) ^ n) ≤
                  discreteRnRatio μ ν L (seq n) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                exact (h_seq_gt n).le
              calc
                ENNReal.ofReal (n + 1 : ℝ)
                    = (ENNReal.ofReal (n + 1 : ℝ) * ENNReal.ofReal ((4 : ℝ) ^ n)) *
                        (ENNReal.ofReal ((4 : ℝ) ^ n))⁻¹ := by
                      rw [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h_4n_pos).ne'
                        ENNReal.ofReal_ne_top, mul_one]
                _ ≤ discreteRnRatio μ ν L (seq n) * (ENNReal.ofReal ((4 : ℝ) ^ n))⁻¹ :=
                      mul_le_mul_of_nonneg_right h_gt_n (zero_le)
        _ = ∫⁻ x in ⋃ n : ℕ, L ⁻¹' {seq n}, (‖φ (L x)‖ₑ) ^ 2 ∂μ := by
              rw [lintegral_iUnion (fun n ↦ hL (measurableSet_singleton _)) h_disj_pre]
        _ ≤ ∫⁻ x, (‖φ (L x)‖ₑ) ^ 2 ∂μ := setLIntegral_le_lintegral _ _
    have h_tsum_top : ∑' n : ℕ, ENNReal.ofReal (n + 1 : ℝ) = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      let N : ℕ := Nat.ceil (r : ℝ)
      have h_le_N : (r : ℝ≥0∞) ≤ ENNReal.ofReal (N + 1 : ℝ) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal ((Nat.le_ceil (r : ℝ)).trans (by linarith))
      exact h_le_N.trans
        (le_tsum (f := fun n : ℕ ↦ ENNReal.ofReal (n + 1 : ℝ)) N)
    rw [h_tsum_top] at h_sum_ge
    exact not_lt_of_ge h_sum_ge h_int_mu
  · rintro ⟨C, hC⟩ f
    exact memLp_pullback_of_rnRatio_le μ ν L hL h_ac hν_fin hC f

private noncomputable def compOpFun {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤)
    (hbound : ∃ C : ℝ≥0, ∀ y, discreteRnRatio μ ν L y ≤ C) (f : Lp ℝ 2 ν) : Lp ℝ 2 μ :=
  (((bounded_compOp_iff μ ν L hL h_ac hν_fin).mpr hbound) f).toLp
    (fun x ↦ (f : Y → ℝ) (L x))

private lemma compOpFun_ae {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤)
    (hbound : ∃ C : ℝ≥0, ∀ y, discreteRnRatio μ ν L y ≤ C) (f : Lp ℝ 2 ν) :
    ((compOpFun μ ν L hL h_ac hν_fin hbound f : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ (f : Y → ℝ) (L x) :=
  MemLp.coeFn_toLp _

private noncomputable def contextualCompOpLM {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤)
    (hbound : ∃ C : ℝ≥0, ∀ y, discreteRnRatio μ ν L y ≤ C) :
    Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := compOpFun μ ν L hL h_ac hν_fin hbound
  map_add' f g := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [compOpFun_ae μ ν L hL h_ac hν_fin hbound (f + g),
      Lp.coeFn_add (compOpFun μ ν L hL h_ac hν_fin hbound f)
        (compOpFun μ ν L hL h_ac hν_fin hbound g),
      compOpFun_ae μ ν L hL h_ac hν_fin hbound f,
      compOpFun_ae μ ν L hL h_ac hν_fin hbound g,
      compOp_well_defined_ae_eq hL h_ac (Lp.coeFn_add f g)] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx2, Pi.add_apply, hx3, hx4, hx5, Pi.add_apply]
  map_smul' c f := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [compOpFun_ae μ ν L hL h_ac hν_fin hbound (c • f),
      Lp.coeFn_smul c (compOpFun μ ν L hL h_ac hν_fin hbound f),
      compOpFun_ae μ ν L hL h_ac hν_fin hbound f,
      compOp_well_defined_ae_eq hL h_ac (Lp.coeFn_smul c f)] with x hx1 hx2 hx3 hx4
    rw [RingHom.id_apply, hx1, hx2, Pi.smul_apply, hx3, hx4, Pi.smul_apply]

/-- Bounded contextual composition operator `C_L : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ` acting by
`(C_L f)(x) = f(L x)` on discrete countable spaces whenever `L_♯ μ ≪ ν` and the discrete
Radon–Nikodym ratio is uniformly bounded (Section 1 Eq. (2), Section 3 Eq. (221)). -/
noncomputable def contextualCompOp {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤)
    (hbound : ∃ C : ℝ≥0, ∀ y, discreteRnRatio μ ν L y ≤ C) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  (contextualCompOpLM μ ν L hL h_ac hν_fin hbound).mkContinuous
    (Real.sqrt (Classical.choose hbound : ℝ≥0)) fun f ↦ by
      change ‖compOpFun μ ν L hL h_ac hν_fin hbound f‖ ≤
        Real.sqrt (Classical.choose hbound : ℝ≥0) * ‖f‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (compOpFun_ae μ ν L hL h_ac hν_fin hbound f)]
      have h_le := eLpNorm_pullback_le_of_rnRatio_le μ ν L hL h_ac hν_fin
        (Classical.choose_spec hbound) f
      have h_ne_top :
          ENNReal.ofReal (Real.sqrt (Classical.choose hbound : ℝ≥0)) * eLpNorm f 2 ν ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top
      have h_toReal := (ENNReal.toReal_le_toReal
        (((bounded_compOp_iff μ ν L hL h_ac hν_fin).mpr hbound) f).eLpNorm_lt_top.ne h_ne_top).mpr
        h_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h_toReal

/-- Almost-everywhere pointwise action `(C_L f)(x) = f(L x)` of `contextualCompOp`
(Section 1 Eq. (2), Section 3 Eq. (221)). -/
theorem contextualCompOp_ae_apply {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤)
    (hbound : ∃ C : ℝ≥0, ∀ y, discreteRnRatio μ ν L y ≤ C) (f : Lp ℝ 2 ν) :
    ((contextualCompOp μ ν L hL h_ac hν_fin hbound f : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x ↦ (f : Y → ℝ) (L x) :=
  compOpFun_ae μ ν L hL h_ac hν_fin hbound f

/-- Operator norm bound `‖C_L f‖ ≤ √C ‖f‖` when `discreteRnRatio μ ν L y ≤ C` everywhere. -/
theorem norm_contextualCompOp_le {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) (ν : Measure Y)
    (L : X → Y) (hL : Measurable L) (h_ac : Measure.map L μ ≪ ν) (hν_fin : ∀ y, ν {y} ≠ ⊤)
    {C : ℝ≥0} (hC : ∀ y, discreteRnRatio μ ν L y ≤ C) (f : Lp ℝ 2 ν) :
    ‖contextualCompOp μ ν L hL h_ac hν_fin ⟨C, hC⟩ f‖ ≤ Real.sqrt C * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (contextualCompOp_ae_apply μ ν L hL h_ac hν_fin ⟨C, hC⟩ f)]
  have h_le := eLpNorm_pullback_le_of_rnRatio_le μ ν L hL h_ac hν_fin hC f
  have h_ne_top : ENNReal.ofReal (Real.sqrt C) * eLpNorm f 2 ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top
  have h_toReal := (ENNReal.toReal_le_toReal
    (memLp_pullback_of_rnRatio_le μ ν L hL h_ac hν_fin hC f).eLpNorm_lt_top.ne h_ne_top).mpr h_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h_toReal

/-! ### Contravariant Functoriality (`sec:intro` Eq. (2), Section 4 line 353) -/

/-- Pushforward absolute continuity is preserved under composition `M ∘ L`. -/
theorem map_comp_absolutelyContinuous {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
    {L : X → Y} {M : Y → Z} (hL : Measurable L) (hM : Measurable M)
    (h_ac_L : Measure.map L μ ≪ ν) (h_ac_M : Measure.map M ν ≪ ξ) :
    Measure.map (M ∘ L) μ ≪ ξ := by
  rw [← Measure.map_map hM hL]
  exact (h_ac_L.map hM).trans h_ac_M

/-- Uniform boundedness of the discrete Radon–Nikodym ratio is preserved under composition
`M ∘ L`. -/
theorem discreteRnRatio_comp_bounded {X Y Z : Type*} [MeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Countable Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
    {L : X → Y} {M : Y → Z} (hL : Measurable L) (hM : Measurable M)
    (h_ac_L : Measure.map L μ ≪ ν) (h_ac_M : Measure.map M ν ≪ ξ)
    (hν_fin : ∀ y, ν {y} ≠ ⊤) (hξ_fin : ∀ z, ξ {z} ≠ ⊤)
    (hbound_L : ∃ C₁ : ℝ≥0, ∀ y, discreteRnRatio μ ν L y ≤ C₁)
    (hbound_M : ∃ C₂ : ℝ≥0, ∀ z, discreteRnRatio ν ξ M z ≤ C₂) :
    ∃ C : ℝ≥0, ∀ z, discreteRnRatio μ ξ (M ∘ L) z ≤ C := by
  rw [← bounded_compOp_iff μ ξ (M ∘ L) (hM.comp hL)
    (map_comp_absolutelyContinuous hL hM h_ac_L h_ac_M) hξ_fin]
  intro f
  let Tf : Lp ℝ 2 ν := contextualCompOp ν ξ M hM h_ac_M hξ_fin hbound_M f
  have hTf_ae : (Tf : Y → ℝ) =ᵐ[ν] fun y ↦ (f : Z → ℝ) (M y) :=
    contextualCompOp_ae_apply ν ξ M hM h_ac_M hξ_fin hbound_M f
  have h_pull_mem : MemLp (fun x ↦ (Tf : Y → ℝ) (L x)) 2 μ :=
    ((bounded_compOp_iff μ ν L hL h_ac_L hν_fin).mpr hbound_L) Tf
  exact h_pull_mem.ae_eq (compOp_well_defined_ae_eq hL h_ac_L hTf_ae)

/-- Contravariant functoriality of contextual composition operators:
`C_{M ∘ L} = C_L ∘ C_M` (Section 1 Eq. (2), line 140; Section 4 line 353). -/
theorem contextualCompOp_comp {X Y Z : Type*} [MeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Countable Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (μ : Measure X) (ν : Measure Y) (ξ : Measure Z)
    (L : X → Y) (M : Y → Z) (hL : Measurable L) (hM : Measurable M)
    (h_ac_L : Measure.map L μ ≪ ν) (h_ac_M : Measure.map M ν ≪ ξ)
    (h_ac_ML : Measure.map (M ∘ L) μ ≪ ξ)
    (hν_fin : ∀ y, ν {y} ≠ ⊤) (hξ_fin : ∀ z, ξ {z} ≠ ⊤)
    (hbound_L : ∃ C₁ : ℝ≥0, ∀ y, discreteRnRatio μ ν L y ≤ C₁)
    (hbound_M : ∃ C₂ : ℝ≥0, ∀ z, discreteRnRatio ν ξ M z ≤ C₂)
    (hbound_ML : ∃ C : ℝ≥0, ∀ z, discreteRnRatio μ ξ (M ∘ L) z ≤ C) :
    contextualCompOp μ ξ (M ∘ L) (hM.comp hL) h_ac_ML hξ_fin hbound_ML =
      (contextualCompOp μ ν L hL h_ac_L hν_fin hbound_L).comp
        (contextualCompOp ν ξ M hM h_ac_M hξ_fin hbound_M) := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext_iff.mpr ?_
  have h1 := contextualCompOp_ae_apply μ ξ (M ∘ L) (hM.comp hL) h_ac_ML hξ_fin hbound_ML f
  have h2 := contextualCompOp_ae_apply μ ν L hL h_ac_L hν_fin hbound_L
    (contextualCompOp ν ξ M hM h_ac_M hξ_fin hbound_M f)
  have h3 := compOp_well_defined_ae_eq hL h_ac_L
    (contextualCompOp_ae_apply ν ξ M hM h_ac_M hξ_fin hbound_M f)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [ContinuousLinearMap.comp_apply, hx1, hx2, hx3]
  rfl

/-! ### Contextual Distributions on Token Sequences and Isometry (`sec:cds`, Remark 1) -/

/-- Section 3.1 Remark 1 (lines 238–240): for any finite measure `ρ` on a measurable space `S`
(such as token sequences `Σ^* = List α`), every bounded measurable observable `φ : S → ℝ`
belongs to `MemLp φ 2 ρ`. -/
theorem memLp_two_of_bdd_of_isFiniteMeasure {S : Type*} [MeasurableSpace S]
    (ρ : Measure S) [IsFiniteMeasure ρ] {φ : S → ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∃ B : ℝ, ∀ x : S, |φ x| ≤ B) :
    MemLp φ 2 ρ := by
  obtain ⟨B, hB⟩ := hφ_bdd
  have h_top : MemLp φ ⊤ ρ :=
    memLp_top_of_bound (E := ℝ) hφ_meas.aestronglyMeasurable (max B 0)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (hB x).trans (le_max_left B 0))
  exact h_top.mono_exponent le_top

/-- Section 3.1 Remark 1 (lines 238–240): when the alphabet `α` is nonempty, the constant
function `1` on `List α` equipped with the discrete measurable space `⊤` is bounded yet does
not belong to `MemLp · 2 Measure.count`. -/
theorem not_memLp_two_const_one_count_list {α : Type*} [Nonempty α] :
    let _ : MeasurableSpace (List α) := ⊤
    (∃ B : ℝ, ∀ _ : List α, |(1 : ℝ)| ≤ B) ∧
      ¬ MemLp (fun _ : List α ↦ (1 : ℝ)) 2 (Measure.count : Measure (List α)) := by
  let _ : MeasurableSpace (List α) := ⊤
  refine ⟨⟨1, fun _ ↦ by norm_num⟩, ?_⟩
  rw [memLp_const_iff (by norm_num) (by norm_num), not_or]
  exact ⟨by norm_num, not_lt_of_ge (by simp [Measure.count_univ])⟩

/-- Section 3.1 Isometry Theorem (line 241), part 1: when `ρ_y = Measure.map L ρ_x`, the
discrete Radon–Nikodym ratio satisfies `discreteRnRatio ρ_x (Measure.map L ρ_x) L y ≤ 1` for
all `y : Y`. -/
theorem discreteRnRatio_map_self_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ_x : Measure X) (L : X → Y) (hL : Measurable L) (y : Y) :
    discreteRnRatio ρ_x (Measure.map L ρ_x) L y ≤ 1 := by
  rw [discreteRnRatio_apply, Measure.map_apply hL (measurableSet_singleton y)]
  exact ENNReal.div_self_le_one

/-- Section 3.1 Isometry Theorem (line 241), part 2: when `ρ_y = Measure.map L ρ_x` and
`(Measure.map L ρ_x) {y} ≠ 0` (with `(Measure.map L ρ_x) {y} ≠ ⊤`), the discrete
Radon–Nikodym ratio equals `1` at `y`. -/
theorem discreteRnRatio_map_self_eq_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ_x : Measure X) (L : X → Y) (hL : Measurable L) (y : Y)
    (hy0 : (Measure.map L ρ_x) {y} ≠ 0) (hy_fin : (Measure.map L ρ_x) {y} ≠ ⊤) :
    discreteRnRatio ρ_x (Measure.map L ρ_x) L y = 1 := by
  rw [discreteRnRatio_apply]
  rw [Measure.map_apply hL (measurableSet_singleton y)] at hy0 hy_fin ⊢
  exact ENNReal.div_self hy0 hy_fin

/-- Section 3.1 Isometry Theorem (line 241), part 3: when `ρ_y = Measure.map L ρ_x` for a
probability measure `ρ_x`, the contextual composition operator `C_L` preserves norms and is a
linear isometry. -/
theorem contextualCompOp_map_self_norm {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ_x : Measure X) [IsProbabilityMeasure ρ_x]
    (L : X → Y) (hL : Measurable L) (f : Lp ℝ 2 (Measure.map L ρ_x)) :
    ‖contextualCompOp ρ_x (Measure.map L ρ_x) L hL Measure.AbsolutelyContinuous.rfl
      (fun _ ↦ measure_ne_top _ _)
      ⟨1, fun y ↦ discreteRnRatio_map_self_le_one ρ_x L hL y⟩ f‖ = ‖f‖ := by
  have h_ae := contextualCompOp_ae_apply ρ_x (Measure.map L ρ_x) L hL
    Measure.AbsolutelyContinuous.rfl (fun _ ↦ measure_ne_top _ _)
    ⟨1, fun y ↦ discreteRnRatio_map_self_le_one ρ_x L hL y⟩ f
  obtain ⟨g, hg_meas, hfg⟩ := (Lp.memLp f).aestronglyMeasurable
  have h_pull : (fun x ↦ (f : Y → ℝ) (L x)) =ᵐ[ρ_x] g ∘ L :=
    compOp_well_defined_ae_eq hL Measure.AbsolutelyContinuous.rfl hfg
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (h_ae.trans h_pull), eLpNorm_congr_ae hfg]
  congr 1
  refine eLpNorm_two_eq_of_sq_eq ?_
  rw [eLpNorm_two_sq (hg_meas.comp_measurable hL).aestronglyMeasurable,
    eLpNorm_two_sq hg_meas.aestronglyMeasurable]
  exact (lintegral_map (hg_meas.measurable.eNorm.pow_const 2) hL).symm

/-- Section 3.1 Isometry Theorem (line 241), part 4: when `ρ_y = Measure.map L ρ_x` for a
probability measure `ρ_x`, `contextualCompOp` is an `Isometry`. -/
theorem contextualCompOp_map_self_isometry {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ_x : Measure X) [IsProbabilityMeasure ρ_x]
    (L : X → Y) (hL : Measurable L) :
    Isometry (contextualCompOp ρ_x (Measure.map L ρ_x) L hL Measure.AbsolutelyContinuous.rfl
      (fun _ ↦ measure_ne_top _ _)
      ⟨1, fun y ↦ discreteRnRatio_map_self_le_one ρ_x L hL y⟩) :=
  AddMonoidHomClass.isometry_of_norm _ (contextualCompOp_map_self_norm ρ_x L hL)

/-- Section 3.1 Isometry Theorem (line 241), part 5: when `ρ_y = Measure.map L ρ_x` for a
probability measure `ρ_x`, `C_L^* C_L = I` on `Lp ℝ 2 (Measure.map L ρ_x)`. -/
theorem contextualCompOp_map_self_adjoint_comp_self {X Y : Type*} [MeasurableSpace X] [Countable Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ_x : Measure X) [IsProbabilityMeasure ρ_x]
    (L : X → Y) (hL : Measurable L) :
    let T := contextualCompOp ρ_x (Measure.map L ρ_x) L hL Measure.AbsolutelyContinuous.rfl
      (fun _ ↦ measure_ne_top _ _)
      ⟨1, fun y ↦ discreteRnRatio_map_self_le_one ρ_x L hL y⟩
    T.adjoint.comp T = ContinuousLinearMap.id ℝ (Lp ℝ 2 (Measure.map L ρ_x)) := by
  intro T
  have h_norm : ∀ f, ‖T f‖ = ‖f‖ := contextualCompOp_map_self_norm ρ_x L hL
  have h_inner : ∀ f g, ⟪T f, T g⟫_ℝ = ⟪f, g⟫_ℝ := by
    intro f g
    have h_add : ‖T (f + g)‖ ^ 2 = ‖f + g‖ ^ 2 := by rw [h_norm]
    rw [T.map_add f g, norm_add_sq_real, norm_add_sq_real, h_norm f, h_norm g] at h_add
    linarith
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_inner_left, h_inner f g]

end Papers.arxiv_2609_22143

end
