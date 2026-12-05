module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Basic

import TauCeti.Probability.ProductMeasure

/-!
# Strict First Exit Times, Unit-Exponential Renewal Space, and Kernel Calculus

This module develops pathwise exit-time, canonical exponential product-space, and interval
exponential-kernel foundations for finite-velocity renewal and telegraph exit problems:

1. **Strict first exit times (`strictFirstExitTime`)**:
   defines `strictFirstExitTime X U ω = sInf {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, 0 < r ∧ t = r ∧
   X r ω ∉ U}`, proves agreement with `MeasureTheory.firstExitTime` when `X 0 ω ∈ U`, establishes
   exit inequalities, boundary attainment (`mem_frontier_of_strictFirstExitTime_lt_top`) for
   continuous paths starting in `U`, and Borel measurability for closed targets `U` both for single
   processes (`measurable_strictFirstExitTime_of_isClosed`) and jointly parametrized processes
   (`measurable_strictFirstExitTime_uncurry_of_isClosed`).
2. **Canonical unit-exponential product space & shift splitting**:
   defines `UnitExpSpace := ℕ → ℝ≥0`, `unitExpProb := Measure.infinitePi (fun _ ↦
   nnrealExpMeasure 1)`, `seqShift`, and `seqSplit`, proves product-measure preservation under
   `seqSplit` (`map_seqSplit_infinitePi`) and `seqShift` (`measurePreserving_seqShift_infinitePi`),
   positivity and nonexplosion of scaled arrival times (`ae_pos_nnrealExpMeasure_one`,
   `ae_forall_pos_and_tendsto_arrival_unitExpProb`), exponential rate scaling
   (`hasLaw_nnrealExp_div`, `hasLaw_nnrealExp_div_nnreal`), and explicit expectation and tail
   formulas (`integral_nnrealExp_div_eq`, `probReal_nnrealExp_div_gt`, `integral_mul_exp_Ioo`).
3. **Renewal contraction uniqueness & exponential-kernel calculus on `[a, b]`**:
   proves uniqueness for coupled backward/forward exponential-kernel renewal inequalities on
   `[a, b]` (`eqOn_Icc_of_renewal_contraction`), continuity on `[a, b]` for integrable densities
   (`continuousOn_expKernelRight`, `continuousOn_expKernelLeft`), and exact interior derivatives
   (`hasDerivAt_expKernelRight`, `hasDerivAt_expKernelLeft`).

## Main declarations

* `strictFirstExitTime`, `strictFirstExitTime_def`, `strictFirstExitTime_apply`,
  `strictFirstExitTime_eq_firstExitTime_of_mem`, `strictFirstExitTime_le_of_notMem`,
  `mem_of_lt_strictFirstExitTime`, `mem_of_lt_strictFirstExitTime_of_mem`,
  `strictFirstExitTime_lt_iff`, `mem_frontier_of_strictFirstExitTime_lt_top`,
  `measurable_strictFirstExitTime_of_isClosed`,
  `measurable_strictFirstExitTime_uncurry_of_isClosed`.
* `UnitExpSpace`, `unitExpProb`, `unitExpProb_def`, `seqShift`, `seqShift_def`, `seqShift_apply`,
  `measurable_seqShift`, `seqSplit`, `seqSplit_def`, `seqSplit_apply`, `seqSplit_fst`,
  `seqSplit_snd`, `measurable_seqSplit`, `map_seqSplit_infinitePi`, `map_seqSplit_unitExpProb`,
  `measurePreserving_seqShift_infinitePi`, `measurePreserving_seqShift_unitExpProb`,
  `ae_pos_nnrealExpMeasure_one`, `hasLaw_nnrealExp_div`, `hasLaw_nnrealExp_div_nnreal`,
  `ae_forall_pos_and_tendsto_arrival_unitExpProb`, `integral_nnrealExp_div_eq`,
  `probReal_nnrealExp_div_gt`, `integral_mul_exp_Ioo`.
* `eqOn_Icc_of_renewal_contraction`, `continuousOn_expKernelRight`, `continuousOn_expKernelLeft`,
  `hasDerivAt_expKernelRight`, `hasDerivAt_expKernelLeft`.

## Source correspondence

Supports the exit-time and renewal analysis of `arXiv:2605.05430`:
* `\label{tau}`, `\label{bsg}`: `strictFirstExitTime`.
* `\label{ujdsys}`, `\label{hjdsys}`, `\label{ujdsys_drift}`, `\label{hjdsysdrift}`,
  `\label{reducedbivpdsys}`, `\label{bivhjdsysredu}`:
  `eqOn_Icc_of_renewal_contraction`, `continuousOn_expKernelRight`,
  `continuousOn_expKernelLeft`, `hasDerivAt_expKernelRight`, `hasDerivAt_expKernelLeft`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Strict First Exit Time -/

section StrictFirstExitTimeBasic

variable {Ω E : Type*}

/-- **Strict first exit time** of a continuous-time process `X : ℝ≥0 → Ω → E` from a set
`U : Set E`, taking the infimum over strictly positive exit times `r > 0`:
`strictFirstExitTime X U ω = sInf {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, 0 < r ∧ t = r ∧ X r ω ∉ U}`. -/
noncomputable def strictFirstExitTime (X : ℝ≥0 → Ω → E) (U : Set E) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, 0 < r ∧ t = r ∧ X r ω ∉ U}

/-- Definitional unfolding of `strictFirstExitTime`. -/
theorem strictFirstExitTime_def (X : ℝ≥0 → Ω → E) (U : Set E) :
    strictFirstExitTime X U =
      fun ω ↦ sInf {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, 0 < r ∧ t = r ∧ X r ω ∉ U} := rfl

/-- Pointwise unfolding of `strictFirstExitTime`. -/
@[simp, grind =]
theorem strictFirstExitTime_apply (X : ℝ≥0 → Ω → E) (U : Set E) (ω : Ω) :
    strictFirstExitTime X U ω =
      sInf {(t : WithTop ℝ≥0) | ∃ r : ℝ≥0, 0 < r ∧ t = r ∧ X r ω ∉ U} := rfl

/-- When the path starts in `U`, `strictFirstExitTime` agrees with `MeasureTheory.firstExitTime`. -/
theorem strictFirstExitTime_eq_firstExitTime_of_mem {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω}
    (h0 : X 0 ω ∈ U) :
    strictFirstExitTime X U ω = MeasureTheory.firstExitTime X U ω := by
  rw [strictFirstExitTime_apply, MeasureTheory.firstExitTime_apply]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨r, _, htr, hr⟩ ↦ ⟨r, htr, hr⟩, fun ⟨r, htr, hr⟩ ↦ ⟨r, ?_, htr, hr⟩⟩
  exact pos_iff_ne_zero.mpr fun hz ↦ hr (hz ▸ h0)

/-- If `X r ω ∉ U` at a strictly positive time `r > 0`, then `strictFirstExitTime X U ω ≤ r`. -/
theorem strictFirstExitTime_le_of_notMem {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω} {r : ℝ≥0}
    (hr_pos : 0 < r) (hr : X r ω ∉ U) :
    strictFirstExitTime X U ω ≤ (r : WithTop ℝ≥0) :=
  sInf_le ⟨r, hr_pos, rfl, hr⟩

/-- At every strictly positive time `s > 0` strictly before `strictFirstExitTime X U ω`, the path
lies in `U`. -/
theorem mem_of_lt_strictFirstExitTime {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω} {s : ℝ≥0}
    (hs_pos : 0 < s) (hs : (s : WithTop ℝ≥0) < strictFirstExitTime X U ω) :
    X s ω ∈ U := by
  by_contra hnot
  exact hs.not_ge (strictFirstExitTime_le_of_notMem hs_pos hnot)

/-- If `X 0 ω ∈ U`, then at every finite time strictly before `strictFirstExitTime X U ω`, the
path lies in `U`. -/
theorem mem_of_lt_strictFirstExitTime_of_mem {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω} {s : ℝ≥0}
    (h0 : X 0 ω ∈ U) (hs : (s : WithTop ℝ≥0) < strictFirstExitTime X U ω) :
    X s ω ∈ U := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s) with rfl | hs_pos
  · exact h0
  · exact mem_of_lt_strictFirstExitTime hs_pos hs

/-- Characterization of `strictFirstExitTime X U ω < t` as the existence of a strictly positive
exit time `r < t`. -/
theorem strictFirstExitTime_lt_iff {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω} {t : ℝ≥0} :
    strictFirstExitTime X U ω < (t : WithTop ℝ≥0) ↔ ∃ r : ℝ≥0, 0 < r ∧ r < t ∧ X r ω ∉ U := by
  constructor
  · intro hlt
    by_contra hno
    have hle : (t : WithTop ℝ≥0) ≤ strictFirstExitTime X U ω := by
      refine le_sInf ?_
      rintro _ ⟨r, hr_pos, rfl, hr_not⟩
      exact WithTop.coe_le_coe.mpr (not_lt.mp fun hrt ↦ hno ⟨r, hr_pos, hrt, hr_not⟩)
    exact hlt.not_ge hle
  · rintro ⟨r, hr_pos, hrt, hr_not⟩
    exact (strictFirstExitTime_le_of_notMem hr_pos hr_not).trans_lt (WithTop.coe_lt_coe.mpr hrt)

end StrictFirstExitTimeBasic

section StrictFirstExitTimeTopology

variable {Ω E : Type*} [TopologicalSpace E]

/-- For a continuous sample path starting inside `U`, if `strictFirstExitTime X U ω < ⊤`, then
the stopped position lies in `frontier U`. -/
theorem mem_frontier_of_strictFirstExitTime_lt_top {X : ℝ≥0 → Ω → E} {U : Set E} {ω : Ω}
    (hcont : Continuous (X · ω)) (h0 : X 0 ω ∈ U)
    (hτ : strictFirstExitTime X U ω < ⊤) :
    X ((strictFirstExitTime X U ω).untopD 0) ω ∈ frontier U := by
  let τ₀ : ℝ≥0 := (strictFirstExitTime X U ω).untopD 0
  have hτ_eq : strictFirstExitTime X U ω = (τ₀ : WithTop ℝ≥0) := by
    cases h : strictFirstExitTime X U ω with
    | top => exact absurd h hτ.ne
    | coe r =>
      dsimp only [τ₀]
      rw [h]
      rfl
  have hclosure_U : X τ₀ ω ∈ closure U := by
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ τ₀) with hzero | hpos
    · rw [← hzero]
      exact subset_closure h0
    · have hlim : Tendsto (fun r ↦ X r ω) (𝓝[<] τ₀) (𝓝 (X τ₀ ω)) :=
        hcont.continuousAt.continuousWithinAt.tendsto
      have hne : (𝓝[<] τ₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      refine isClosed_closure.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
      have hrt : (r : WithTop ℝ≥0) < strictFirstExitTime X U ω := by
        rw [hτ_eq]
        exact WithTop.coe_lt_coe.mpr (mem_Iio.mp hr)
      exact subset_closure (mem_of_lt_strictFirstExitTime_of_mem h0 hrt)
  have hclosure_compl : X τ₀ ω ∈ closure Uᶜ := by
    have hseq : ∀ n : ℕ, ∃ r : ℝ≥0,
        τ₀ ≤ r ∧ r < τ₀ + 1 / ((n : ℝ≥0) + 1) ∧ X r ω ∈ Uᶜ := by
      intro n
      have hlt : strictFirstExitTime X U ω < ((τ₀ + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) := by
        rw [hτ_eq]
        exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right τ₀ (by positivity))
      obtain ⟨r, hr_pos, hr_lt, hr_not⟩ := strictFirstExitTime_lt_iff.mp hlt
      have hr_ge : τ₀ ≤ r := by
        rw [← WithTop.coe_le_coe, ← hτ_eq]
        exact strictFirstExitTime_le_of_notMem hr_pos hr_not
      exact ⟨r, hr_ge, hr_lt, hr_not⟩
    choose r hr_ge hr_lt hr_not using hseq
    have hr_tend : Tendsto r atTop (𝓝 τ₀) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hr_ge
        (fun n ↦ (hr_lt n).le)
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.add hdiv
    exact isClosed_closure.mem_of_tendsto (hcont.continuousAt.tendsto.comp hr_tend)
      (Eventually.of_forall fun n ↦ subset_closure (hr_not n))
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hclosure_U, hclosure_compl⟩

end StrictFirstExitTimeTopology

section StrictFirstExitTimeMeasurability

/-- Strict first exit from a closed set `U` is Borel measurable whenever every time slice `X t` is
measurable and sample paths are everywhere continuous. -/
@[fun_prop]
theorem measurable_strictFirstExitTime_of_isClosed {Ω E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → E} {U : Set E} (hU : IsClosed U)
    (hcont : ∀ ω, Continuous (X · ω)) (hmeas : ∀ t : ℝ≥0, Measurable (X t)) :
    Measurable (strictFirstExitTime X U) := by
  let d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hpre_coe (t : ℝ≥0) :
      strictFirstExitTime X U ⁻¹' Set.Iio (t : WithTop ℝ≥0) =
        ⋃ k : ℕ, ⋃ (_ : 0 < d k ∧ d k < t), X (d k) ⁻¹' Uᶜ := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, strictFirstExitTime_lt_iff]
    constructor
    · rintro ⟨r, hr_pos, hrt, hr_not⟩
      have hopen : IsOpen (Set.Ioo (0 : ℝ≥0) t ∩ (X · ω) ⁻¹' Uᶜ) :=
        isOpen_Ioo.inter (hU.isOpen_compl.preimage (hcont ω))
      obtain ⟨k, hk⟩ := hd.exists_mem_open hopen ⟨r, ⟨hr_pos, hrt⟩, hr_not⟩
      exact ⟨k, hk.1, hk.2⟩
    · rintro ⟨k, ⟨hk_pos, hk_lt⟩, hk_not⟩
      exact ⟨d k, hk_pos, hk_lt, hk_not⟩
  have hmeas_coe (t : ℝ≥0) :
      MeasurableSet (strictFirstExitTime X U ⁻¹' Set.Iio (t : WithTop ℝ≥0)) := by
    rw [hpre_coe t]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      hmeas (d k) hU.isOpen_compl.measurableSet
  refine measurable_of_Iio fun a ↦ ?_
  cases a with
  | top =>
    have hpre_top : strictFirstExitTime X U ⁻¹' Set.Iio (⊤ : WithTop ℝ≥0) =
        ⋃ n : ℕ, strictFirstExitTime X U ⁻¹' Set.Iio ((n : ℝ≥0) : WithTop ℝ≥0) := by
      ext ω
      simp only [mem_preimage, mem_Iio, mem_iUnion]
      constructor
      · intro hlt
        cases h : strictFirstExitTime X U ω with
        | top => exact absurd h hlt.ne
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_gt r
          exact ⟨n, WithTop.coe_lt_coe.mpr hn⟩
      · rintro ⟨n, hn⟩
        exact hn.trans (WithTop.coe_lt_top (n : ℝ≥0))
    rw [hpre_top]
    exact MeasurableSet.iUnion fun n ↦ hmeas_coe (n : ℝ≥0)
  | coe t => exact hmeas_coe t

/-- Joint-parameter Borel measurability of `strictFirstExitTime` for closed targets `U` when paths
are continuous in time and `(p, ω) ↦ X p t ω` is jointly measurable at each fixed `t`. -/
theorem measurable_strictFirstExitTime_uncurry_of_isClosed {P Ω E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace P] [MeasurableSpace Ω]
    {X : P → ℝ≥0 → Ω → E} {U : Set E} (hU : IsClosed U)
    (hcont : ∀ p ω, Continuous (X p · ω))
    (hmeas : ∀ t : ℝ≥0, Measurable (fun z : P × Ω ↦ X z.1 t z.2)) :
    Measurable (fun z : P × Ω ↦ strictFirstExitTime (X z.1) U z.2) := by
  let Y : ℝ≥0 → (P × Ω) → E := fun t z ↦ X z.1 t z.2
  have hY_eq : (fun z : P × Ω ↦ strictFirstExitTime (X z.1) U z.2) =
      strictFirstExitTime Y U := by
    ext z
    rfl
  rw [hY_eq]
  exact measurable_strictFirstExitTime_of_isClosed hU (fun z ↦ hcont z.1 z.2) hmeas

end StrictFirstExitTimeMeasurability

/-! ### 2. Canonical Unit-Exponential Product Space and Shift Splitting -/

section UnitExpSpace

/-- Canonical infinite-product sample space of i.i.d. unit-rate exponential waiting times. -/
abbrev UnitExpSpace : Type := ℕ → ℝ≥0

/-- Canonical probability measure on `UnitExpSpace` with i.i.d. `nnrealExpMeasure 1` coordinates. -/
noncomputable def unitExpProb : Measure UnitExpSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1)

/-- Definitional unfolding of `ProbabilityTheory.unitExpProb`. -/
theorem unitExpProb_def :
    unitExpProb = Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) := rfl

instance instIsProbabilityMeasureUnitExpProb : IsProbabilityMeasure unitExpProb := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  rw [unitExpProb_def]
  infer_instance

/-- Left shift on infinite sequences `ℕ → α`, dropping coordinate `0`. -/
def seqShift {α : Type*} (ω : ℕ → α) (n : ℕ) : α := ω (n + 1)

/-- Definitional unfolding of `ProbabilityTheory.seqShift`. -/
theorem seqShift_def {α : Type*} (ω : ℕ → α) : seqShift ω = fun n ↦ ω (n + 1) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.seqShift`. -/
@[simp, grind =]
theorem seqShift_apply {α : Type*} (ω : ℕ → α) (n : ℕ) : seqShift ω n = ω (n + 1) := rfl

/-- Measurability of `ProbabilityTheory.seqShift`. -/
@[fun_prop]
theorem measurable_seqShift {α : Type*} [MeasurableSpace α] : Measurable (seqShift (α := α)) :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)

/-- Splits a sequence `ω : ℕ → α` into its head `ω 0` and shifted tail `seqShift ω`. -/
def seqSplit {α : Type*} (ω : ℕ → α) : α × (ℕ → α) := (ω 0, seqShift ω)

/-- Definitional unfolding of `ProbabilityTheory.seqSplit`. -/
theorem seqSplit_def {α : Type*} (ω : ℕ → α) : seqSplit ω = (ω 0, seqShift ω) := rfl

/-- Evaluation of `ProbabilityTheory.seqSplit`. -/
@[simp, grind =]
theorem seqSplit_apply {α : Type*} (ω : ℕ → α) : seqSplit ω = (ω 0, seqShift ω) := rfl

/-- First coordinate of `ProbabilityTheory.seqSplit`. -/
theorem seqSplit_fst {α : Type*} (ω : ℕ → α) : (seqSplit ω).1 = ω 0 := rfl

/-- Second coordinate of `ProbabilityTheory.seqSplit`. -/
theorem seqSplit_snd {α : Type*} (ω : ℕ → α) : (seqSplit ω).2 = seqShift ω := rfl

/-- Measurability of `ProbabilityTheory.seqSplit`. -/
@[fun_prop]
theorem measurable_seqSplit {α : Type*} [MeasurableSpace α] : Measurable (seqSplit (α := α)) :=
  (measurable_pi_apply 0).prodMk measurable_seqShift

/-- Pushing an i.i.d. infinite product measure forward along `seqSplit` factors it into the
head factor and the infinite product tail. -/
theorem map_seqSplit_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map seqSplit =
      μ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  let e : Option ℕ ≃ ℕ :=
    { toFun := fun o ↦ match o with
        | none => 0
        | some n => n + 1
      invFun := fun n ↦ match n with
        | 0 => none
        | n + 1 => some n
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  let φ : (Option ℕ → α) ≃ᵐ (ℕ → α) := MeasurableEquiv.piCongrLeft (fun _ ↦ α) e
  have hpi : (Measure.infinitePi (fun _ : Option ℕ ↦ μ)).map φ =
      Measure.infinitePi (fun _ : ℕ ↦ μ) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ μ) e
  have hcomp : seqSplit ∘ φ = fun x : Option ℕ → α ↦ (x none, fun i : ℕ ↦ x (some i)) := by
    ext x
    · simp only [Function.comp_apply, seqSplit_apply, φ, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply]
      change x (e.symm 0) = x none
      rfl
    · simp only [Function.comp_apply, seqSplit_apply, seqShift_apply, φ,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      change x (e.symm _) = x (some _)
      rfl
  conv_lhs => rw [← hpi]
  rw [Measure.map_map measurable_seqSplit φ.measurable, hcomp]
  exact TauCeti.MeasureTheory.Measure.infinitePi_map_none_some (fun _ : Option ℕ ↦ μ)

/-- Splitting the canonical `unitExpProb` measure under `seqSplit` produces
`(nnrealExpMeasure 1).prod unitExpProb`. -/
theorem map_seqSplit_unitExpProb :
    unitExpProb.map seqSplit = (TauCeti.Probability.nnrealExpMeasure 1).prod unitExpProb := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  rw [unitExpProb_def]
  exact map_seqSplit_infinitePi (TauCeti.Probability.nnrealExpMeasure 1)

/-- The sequence shift `seqShift` preserves every i.i.d. infinite product probability measure. -/
theorem measurePreserving_seqShift_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (seqShift (α := α))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) (Measure.infinitePi (fun _ : ℕ ↦ μ)) where
  measurable := measurable_seqShift
  map_eq := by
    have hcomp : seqShift (α := α) = Prod.snd ∘ seqSplit := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_seqSplit, map_seqSplit_infinitePi μ,
      Measure.map_snd_prod, measure_univ, one_smul]

/-- The sequence shift `seqShift` preserves `unitExpProb`. -/
theorem measurePreserving_seqShift_unitExpProb :
    MeasurePreserving (seqShift (α := ℝ≥0)) unitExpProb unitExpProb := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  rw [unitExpProb_def]
  exact measurePreserving_seqShift_infinitePi (TauCeti.Probability.nnrealExpMeasure 1)

/-- A unit-rate `ℝ≥0`-exponential variable is almost surely strictly positive. -/
theorem ae_pos_nnrealExpMeasure_one :
    ∀ᵐ u ∂TauCeti.Probability.nnrealExpMeasure 1, (0 : ℝ≥0) < u := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi]
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
  exact Real.toNNReal_pos.mpr hx

/-- Dividing a unit-rate `ℝ≥0`-exponential variable by `lam > 0` yields `expMeasure lam`. -/
theorem hasLaw_nnrealExp_div {lam : ℝ} (hlam : 0 < lam) :
    HasLaw (fun u : ℝ≥0 ↦ (u : ℝ) / lam) (expMeasure lam)
      (TauCeti.Probability.nnrealExpMeasure 1) where
  aemeasurable := (continuous_subtype_val.div_const lam).measurable.aemeasurable
  map_eq := by
    have hmeas : Measurable (fun u : ℝ≥0 ↦ (u : ℝ) / lam) :=
      continuous_subtype_val.div_const lam |>.measurable
    rw [TauCeti.Probability.nnrealExpMeasure_def, Measure.map_map hmeas measurable_real_toNNReal]
    have hae : ((fun u : ℝ≥0 ↦ (u : ℝ) / lam) ∘ Real.toNNReal) =ᵐ[expMeasure 1]
        fun x : ℝ ↦ lam⁻¹ * x := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
      simp only [Function.comp_apply, Real.coe_toNNReal x hx.le, div_eq_inv_mul]
    rw [Measure.map_congr hae, TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hlam),
      one_div, inv_inv]

/-- Dividing a unit-rate `ℝ≥0`-exponential variable by `Real.toNNReal lam` (`lam > 0`) yields
`nnrealExpMeasure lam`. -/
theorem hasLaw_nnrealExp_div_nnreal {lam : ℝ} (hlam : 0 < lam) :
    HasLaw (fun u : ℝ≥0 ↦ u / Real.toNNReal lam) (TauCeti.Probability.nnrealExpMeasure lam)
      (TauCeti.Probability.nnrealExpMeasure 1) := by
  have hcomp : (fun u : ℝ≥0 ↦ u / Real.toNNReal lam) =
      Real.toNNReal ∘ (fun u : ℝ≥0 ↦ (u : ℝ) / lam) := by
    ext u
    simp only [Function.comp_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
    exact (Real.coe_toNNReal _ (div_nonneg u.2 hlam.le)).symm
  rw [hcomp, TauCeti.Probability.nnrealExpMeasure_def]
  exact (hasLaw_map measurable_real_toNNReal.aemeasurable).comp (hasLaw_nnrealExp_div hlam)

/-- Under `unitExpProb`, any sequence of increments `c n * ω n` bounded below by `c₀ > 0` has
almost surely everywhere-positive increments and divergent arrival times. -/
theorem ae_forall_pos_and_tendsto_arrival_unitExpProb {c : ℕ → ℝ≥0} {c₀ : ℝ≥0}
    (hc₀ : 0 < c₀) (hc : ∀ n, c₀ ≤ c n) :
    ∀ᵐ ω ∂unitExpProb, (∀ n, 0 < c n * ω n) ∧
      Tendsto (fun n ↦ TauCeti.Probability.arrival (fun i w ↦ c i * w i) n ω) atTop atTop := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hindep : iIndepFun (fun (n : ℕ) (ω : UnitExpSpace) ↦ ω n) unitExpProb := by
    rw [unitExpProb_def]
    exact iIndepFun_infinitePi (X := fun _ (u : ℝ≥0) ↦ u) fun _ ↦ measurable_id
  have hlaw (n : ℕ) : HasLaw (fun ω : UnitExpSpace ↦ ω n)
      (TauCeti.Probability.nnrealExpMeasure 1) unitExpProb := by
    rw [unitExpProb_def]
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) n).hasLaw
  have hid (n : ℕ) : IdentDistrib (fun ω : UnitExpSpace ↦ ω n)
      (fun ω : UnitExpSpace ↦ ω 0) unitExpProb unitExpProb :=
    ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hlaw n).map_eq.trans (hlaw 0).map_eq.symm⟩
  have hpos_coord : ∀ᵐ ω ∂unitExpProb, ∀ n, 0 < ω n := by
    refine ae_all_iff.mpr fun n ↦ ?_
    exact (hlaw n).ae_iff measurableSet_Ioi.mem |>.mpr ae_pos_nnrealExpMeasure_one
  have hzero : unitExpProb {ω : UnitExpSpace | ω 0 = 0} < 1 := by
    have hnull : unitExpProb {ω : UnitExpSpace | ω 0 = 0} = 0 := by
      refine measure_mono_null (fun ω (hω : ω 0 = 0) ↦ ?_) (ae_iff.mp hpos_coord)
      intro hpos
      exact (hpos 0).ne' hω
    rw [hnull]
    exact zero_lt_one
  have htend := TauCeti.Probability.ae_tendsto_arrival_atTop
    (T := fun n (ω : UnitExpSpace) ↦ ω n) hindep hid hzero
  filter_upwards [hpos_coord, htend] with ω hω_pos hω_tend
  refine ⟨fun n ↦ mul_pos (hc₀.trans_le (hc n)) (hω_pos n), ?_⟩
  refine tendsto_atTop_mono (fun n ↦ ?_) (hω_tend.const_mul_atTop hc₀)
  simp only [TauCeti.Probability.arrival_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (ω i).2

/-- Integration of `f ((u : ℝ) / lam)` against `nnrealExpMeasure 1` equals the Lebesgue integral
of `(lam * Real.exp (-(lam * s))) • f s` over `(0, ∞)`. -/
theorem integral_nnrealExp_div_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : 0 < lam) (f : ℝ → E) :
    ∫ u, f ((u : ℝ) / lam) ∂TauCeti.Probability.nnrealExpMeasure 1 =
      ∫ s in Set.Ioi (0 : ℝ), (lam * Real.exp (-(lam * s))) • f s := by
  let φ : ℝ≥0 → ℝ := fun u ↦ (u : ℝ) / lam
  have hφ_closed : Topology.IsClosedEmbedding φ := by
    have hdiv : Topology.IsClosedEmbedding (fun x : ℝ ↦ x * lam⁻¹) :=
      (Homeomorph.mulRight₀ lam⁻¹ (inv_ne_zero hlam.ne')).isClosedEmbedding
    have hdiv' : Topology.IsClosedEmbedding (fun x : ℝ ↦ x / lam) := by
      simpa only [div_eq_mul_inv] using hdiv
    exact hdiv'.comp isClosed_Ici.isClosedEmbedding_subtypeVal
  rw [← hφ_closed.integral_map f, (hasLaw_nnrealExp_div hlam).map_eq]
  exact TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam f

/-- Real tail probability `(nnrealExpMeasure 1).real {u | t₀ < (u : ℝ) / lam}` for `lam > 0` and
`t₀ ≥ 0`. -/
theorem probReal_nnrealExp_div_gt {lam t₀ : ℝ} (hlam : 0 < lam) (ht₀ : 0 ≤ t₀) :
    (TauCeti.Probability.nnrealExpMeasure 1).real {u : ℝ≥0 | t₀ < (u : ℝ) / lam} =
      Real.exp (-(lam * t₀)) := by
  rw [(hasLaw_nnrealExp_div hlam).measureReal_eq (p := fun x : ℝ ↦ t₀ < x) measurableSet_Ioi]
  change (expMeasure lam).real (Set.Ioi t₀) = Real.exp (-(lam * t₀))
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure hlam t₀, ite_eq_left ht₀]

/-- Explicit expectation integral `∫ s in (0, t₀), s * (lam * exp (-(lam * s)))` for `lam > 0`
and `t₀ ≥ 0`. -/
theorem integral_mul_exp_Ioo {lam t₀ : ℝ} (hlam : 0 < lam) (ht₀ : 0 ≤ t₀) :
    ∫ s in Set.Ioo (0 : ℝ) t₀, s * (lam * Real.exp (-(lam * s))) =
      (1 - Real.exp (-(lam * t₀))) / lam - t₀ * Real.exp (-(lam * t₀)) := by
  let f : ℝ → ℝ := fun s ↦ s * (lam * Real.exp (-(lam * s)))
  let F : ℝ → ℝ := fun s ↦ -(s + 1 / lam) * Real.exp (-(lam * s))
  have hderiv (s : ℝ) : HasDerivAt F (f s) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x + 1 / lam)) (-1) s :=
      ((hasDerivAt_id s).add_const (1 / lam)).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam * x))) (-lam * Real.exp (-(lam * s))) s := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -(lam * x)) (-lam) s := by
        convert ((hasDerivAt_id s).const_mul (-lam)) using 1
        · funext x
          simp only [id_eq]
          ring
        · ring
      simpa [mul_comm] using hlin.exp
    convert h1.mul h2 using 1
    simp only [f]
    field_simp [hlam.ne']
    ring
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₀,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hf_cont.intervalIntegrable _ _)]
  simp only [F, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_add]
  field_simp [hlam.ne']
  ring

end UnitExpSpace

/-! ### 3. Renewal Contraction Uniqueness and Exponential-Kernel Calculus -/

section RenewalContractionAndKernels

/-- Uniqueness on `[a, b]` for coupled bounded renewal integral inequalities with positive
exponential rates `k₀, k₁ > 0`. -/
theorem eqOn_Icc_of_renewal_contraction {E : Type*} [NormedAddCommGroup E]
    {a b k₀ k₁ M : ℝ} (hab : a < b) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hM : 0 ≤ M)
    {f₀ f₁ g₀ g₁ : ℝ → E}
    (hbound : ∀ x ∈ Set.Icc a b, ‖f₀ x - g₀ x‖ ≤ M ∧ ‖f₁ x - g₁ x‖ ≤ M)
    (hm₀ : AEStronglyMeasurable (fun y ↦ ‖f₀ y - g₀ y‖) (volume.restrict (Set.Icc a b)))
    (hm₁ : AEStronglyMeasurable (fun y ↦ ‖f₁ y - g₁ y‖) (volume.restrict (Set.Icc a b)))
    (hineq₀ : ∀ x ∈ Set.Icc a b,
      ‖f₀ x - g₀ x‖ ≤ ∫ y in x..b, k₀ * Real.exp (-k₀ * (y - x)) * ‖f₁ y - g₁ y‖)
    (hineq₁ : ∀ x ∈ Set.Icc a b,
      ‖f₁ x - g₁ x‖ ≤ ∫ y in a..x, k₁ * Real.exp (-k₁ * (x - y)) * ‖f₀ y - g₀ y‖) :
    ∀ x ∈ Set.Icc a b, f₀ x = g₀ x ∧ f₁ x = g₁ x := by
  let q : ℝ := max (1 - Real.exp (-k₀ * (b - a))) (1 - Real.exp (-k₁ * (b - a)))
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hq_nonneg : 0 ≤ q := le_trans (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
    (le_max_left _ _)
  have hq_lt_one : q < 1 := max_lt
    (sub_lt_self 1 (Real.exp_pos _)) (sub_lt_self 1 (Real.exp_pos _))
  have hkernel_right (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ∫ y in x..b, k₀ * Real.exp (-k₀ * (y - x)) = 1 - Real.exp (-k₀ * (b - x)) := by
    let F : ℝ → ℝ := fun y ↦ -Real.exp (-k₀ * (y - x))
    have hderiv (y : ℝ) : HasDerivAt F (k₀ * Real.exp (-k₀ * (y - x))) y := by
      have hlin : HasDerivAt (fun t ↦ -k₀ * (t - x)) (-k₀) y := by
        simpa using ((hasDerivAt_id y).sub_const x).const_mul (-k₀)
      convert hlin.exp.neg using 1
      ring
    have hcont : Continuous (fun y ↦ k₀ * Real.exp (-k₀ * (y - x))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
      (hcont.intervalIntegrable x b)]
    simp only [F, sub_self, mul_zero, Real.exp_zero]
    ring
  have hkernel_left (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ∫ y in a..x, k₁ * Real.exp (-k₁ * (x - y)) = 1 - Real.exp (-k₁ * (x - a)) := by
    let F : ℝ → ℝ := fun y ↦ Real.exp (-k₁ * (x - y))
    have hderiv (y : ℝ) : HasDerivAt F (k₁ * Real.exp (-k₁ * (x - y))) y := by
      have hlin : HasDerivAt (fun t ↦ -k₁ * (x - t)) k₁ y := by
        simpa using (hasDerivAt_const y x |>.sub (hasDerivAt_id y)).const_mul (-k₁)
      simpa [F, mul_comm] using hlin.exp
    have hcont : Continuous (fun y ↦ k₁ * Real.exp (-k₁ * (x - y))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
      (hcont.intervalIntegrable a x)]
    simp only [F, sub_self, mul_zero, Real.exp_zero]
  have hint_right (x : ℝ) (hx : x ∈ Set.Icc a b) :
      IntervalIntegrable (fun y ↦ k₀ * Real.exp (-k₀ * (y - x)) * ‖f₁ y - g₁ y‖) volume x b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2]
    have hsub : Set.Ioc x b ⊆ Set.Icc a b := fun y hy ↦ ⟨hx.1.trans hy.1.le, hy.2⟩
    have hm_sub : AEStronglyMeasurable (fun y ↦ ‖f₁ y - g₁ y‖) (volume.restrict (Set.Ioc x b)) :=
      hm₁.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hker_cont : Continuous (fun y ↦ k₀ * Real.exp (-k₀ * (y - x))) := by fun_prop
    refine (Integrable.of_bound (hker_cont.aestronglyMeasurable.mul hm_sub) (k₀ * M) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hker_nonneg : 0 ≤ k₀ * Real.exp (-k₀ * (y - x)) := by positivity
    have hker_le : k₀ * Real.exp (-k₀ * (y - x)) ≤ k₀ := by
      refine mul_le_of_le_one_right hk₀.le (Real.exp_le_one_iff.mpr ?_)
      nlinarith [hy.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hker_nonneg (norm_nonneg _))]
    exact mul_le_mul hker_le (hbound y (hsub hy)).2 (norm_nonneg _) hk₀.le
  have hint_left (x : ℝ) (hx : x ∈ Set.Icc a b) :
      IntervalIntegrable (fun y ↦ k₁ * Real.exp (-k₁ * (x - y)) * ‖f₀ y - g₀ y‖) volume a x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
    have hsub : Set.Ioc a x ⊆ Set.Icc a b := fun y hy ↦ ⟨hy.1.le, hy.2.trans hx.2⟩
    have hm_sub : AEStronglyMeasurable (fun y ↦ ‖f₀ y - g₀ y‖) (volume.restrict (Set.Ioc a x)) :=
      hm₀.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hker_cont : Continuous (fun y ↦ k₁ * Real.exp (-k₁ * (x - y))) := by fun_prop
    refine (Integrable.of_bound (hker_cont.aestronglyMeasurable.mul hm_sub) (k₁ * M) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hker_nonneg : 0 ≤ k₁ * Real.exp (-k₁ * (x - y)) := by positivity
    have hker_le : k₁ * Real.exp (-k₁ * (x - y)) ≤ k₁ := by
      refine mul_le_of_le_one_right hk₁.le (Real.exp_le_one_iff.mpr ?_)
      nlinarith [hy.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hker_nonneg (norm_nonneg _))]
    exact mul_le_mul hker_le (hbound y (hsub hy)).1 (norm_nonneg _) hk₁.le
  have hiter : ∀ n : ℕ, ∀ x ∈ Set.Icc a b,
      ‖f₀ x - g₀ x‖ ≤ M * q ^ n ∧ ‖f₁ x - g₁ x‖ ≤ M * q ^ n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simpa using hbound x hx
    | succ n ih =>
      intro x hx
      have hC_nonneg : 0 ≤ M * q ^ n := mul_nonneg hM (pow_nonneg hq_nonneg n)
      constructor
      · have hconst_int : IntervalIntegrable
            (fun y ↦ k₀ * Real.exp (-k₀ * (y - x)) * (M * q ^ n)) volume x b := by
          have : Continuous (fun y ↦ k₀ * Real.exp (-k₀ * (y - x)) * (M * q ^ n)) := by fun_prop
          exact this.intervalIntegrable x b
        have hmono := intervalIntegral.integral_mono_on hx.2 (hint_right x hx) hconst_int
          fun y hy ↦ mul_le_mul_of_nonneg_left (ih y ⟨hx.1.trans hy.1, hy.2⟩).2 (by positivity)
        have hval : ∫ y in x..b, k₀ * Real.exp (-k₀ * (y - x)) * (M * q ^ n) =
            (1 - Real.exp (-k₀ * (b - x))) * (M * q ^ n) := by
          rw [intervalIntegral.integral_mul_const, hkernel_right x hx]
        have hq0 : 1 - Real.exp (-k₀ * (b - x)) ≤ q := by
          refine le_trans (sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1) (le_max_left _ _)
          nlinarith [hx.1]
        calc
          ‖f₀ x - g₀ x‖ ≤ ∫ y in x..b, k₀ * Real.exp (-k₀ * (y - x)) * ‖f₁ y - g₁ y‖ :=
            hineq₀ x hx
          _ ≤ (1 - Real.exp (-k₀ * (b - x))) * (M * q ^ n) := hmono.trans_eq hval
          _ ≤ q * (M * q ^ n) := mul_le_mul_of_nonneg_right hq0 hC_nonneg
          _ = M * q ^ (n + 1) := by ring
      · have hconst_int : IntervalIntegrable
            (fun y ↦ k₁ * Real.exp (-k₁ * (x - y)) * (M * q ^ n)) volume a x := by
          have : Continuous (fun y ↦ k₁ * Real.exp (-k₁ * (x - y)) * (M * q ^ n)) := by fun_prop
          exact this.intervalIntegrable a x
        have hmono := intervalIntegral.integral_mono_on hx.1 (hint_left x hx) hconst_int
          fun y hy ↦ mul_le_mul_of_nonneg_left (ih y ⟨hy.1, hy.2.trans hx.2⟩).1 (by positivity)
        have hval : ∫ y in a..x, k₁ * Real.exp (-k₁ * (x - y)) * (M * q ^ n) =
            (1 - Real.exp (-k₁ * (x - a))) * (M * q ^ n) := by
          rw [intervalIntegral.integral_mul_const, hkernel_left x hx]
        have hq1 : 1 - Real.exp (-k₁ * (x - a)) ≤ q := by
          refine le_trans (sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1) (le_max_right _ _)
          nlinarith [hx.2]
        calc
          ‖f₁ x - g₁ x‖ ≤ ∫ y in a..x, k₁ * Real.exp (-k₁ * (x - y)) * ‖f₀ y - g₀ y‖ :=
            hineq₁ x hx
          _ ≤ (1 - Real.exp (-k₁ * (x - a))) * (M * q ^ n) := hmono.trans_eq hval
          _ ≤ q * (M * q ^ n) := mul_le_mul_of_nonneg_right hq1 hC_nonneg
          _ = M * q ^ (n + 1) := by ring
  have hlim : Tendsto (fun n : ℕ ↦ M * q ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one)
  intro x hx
  have h0_le : ‖f₀ x - g₀ x‖ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hiter n x hx).1)
  have h1_le : ‖f₁ x - g₁ x‖ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hiter n x hx).2)
  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp h0_le), sub_eq_zero.mp (norm_le_zero_iff.mp h1_le)⟩

private lemma integrableOn_exp_mul_smul_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b α : ℝ} {g : ℝ → E} (hg : IntegrableOn g (Set.Icc a b)) :
    IntegrableOn (fun y ↦ (α * Real.exp (-α * y)) • g y) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ α * Real.exp (-α * y)) (Set.Icc a b) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine hg.bdd_smul C (hcont.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact hC y hy

private lemma expKernelRight_eq_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b k : ℝ) (g : ℝ → E) :
    (fun t ↦ ∫ y in t..b, (k * Real.exp (-k * (y - t))) • g y) =
      fun t ↦ Real.exp (k * t) • ∫ y in t..b, (k * Real.exp (-k * y)) • g y := by
  ext t
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [smul_smul, mul_left_comm, ← Real.exp_add]
  congr 3
  ring

private lemma expKernelLeft_eq_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a k : ℝ) (g : ℝ → E) :
    (fun t ↦ ∫ y in a..t, (k * Real.exp (-k * (t - y))) • g y) =
      fun t ↦ Real.exp (-k * t) • ∫ y in a..t, (k * Real.exp (k * y)) • g y := by
  ext t
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [smul_smul, mul_left_comm, ← Real.exp_add]
  congr 3
  ring

/-- Continuity on `[a, b]` of the right-looking exponential kernel integral
`x ↦ ∫ y in x..b, (k * Real.exp (-k * (y - x))) • g y` whenever `IntegrableOn g (Set.Icc a b)`. -/
theorem continuousOn_expKernelRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b k : ℝ} {g : ℝ → E} (hg : IntegrableOn g (Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ y in x..b, (k * Real.exp (-k * (y - x))) • g y) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · rw [expKernelRight_eq_exp_smul]
    have hcont_exp : ContinuousOn (fun x : ℝ ↦ Real.exp (k * x)) (Set.Icc a b) := by fun_prop
    have hint : IntegrableOn (fun y ↦ (k * Real.exp (-k * y)) • g y) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact integrableOn_exp_mul_smul_Icc hg
    have hprim :
        ContinuousOn (fun x ↦ ∫ y in x..b, (k * Real.exp (-k * y)) • g y) (Set.Icc a b) := by
      rw [← Set.uIcc_of_le hab]
      exact intervalIntegral.continuousOn_primitive_interval_left hint
    exact hcont_exp.smul hprim
  · rw [Set.Icc_eq_empty hab]
    exact continuousOn_empty _

/-- Continuity on `[a, b]` of the left-looking exponential kernel integral
`x ↦ ∫ y in a..x, (k * Real.exp (-k * (x - y))) • g y` whenever `IntegrableOn g (Set.Icc a b)`. -/
theorem continuousOn_expKernelLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b k : ℝ} {g : ℝ → E} (hg : IntegrableOn g (Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ y in a..x, (k * Real.exp (-k * (x - y))) • g y) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · rw [expKernelLeft_eq_exp_smul]
    have hcont_exp : ContinuousOn (fun x : ℝ ↦ Real.exp (-k * x)) (Set.Icc a b) := by fun_prop
    have hint : IntegrableOn (fun y ↦ (k * Real.exp (k * y)) • g y) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      have hneg := integrableOn_exp_mul_smul_Icc (α := -k) hg
      simpa [neg_neg, neg_smul] using hneg.neg
    have hprim :
        ContinuousOn (fun x ↦ ∫ y in a..x, (k * Real.exp (k * y)) • g y) (Set.Icc a b) := by
      rw [← Set.uIcc_of_le hab]
      exact intervalIntegral.continuousOn_primitive_interval hint
    exact hcont_exp.smul hprim
  · rw [Set.Icc_eq_empty hab]
    exact continuousOn_empty _

/-- Interior derivative of the right-looking exponential kernel integral `F₊ t = ∫ y in t..b,
(k * Real.exp (-k * (y - t))) • g y` for continuous `g` on `[a, b]` and `x ∈ (a, b)`:
`HasDerivAt F₊ (k • (F₊ x - g x)) x`. -/
theorem hasDerivAt_expKernelRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b k : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ ∫ y in t..b, (k * Real.exp (-k * (y - t))) • g y)
      (k • ((∫ y in x..b, (k * Real.exp (-k * (y - x))) • g y) - g x)) x := by
  let h : ℝ → E := fun y ↦ (k * Real.exp (-k * y)) • g y
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    (by fun_prop : ContinuousOn (fun y : ℝ ↦ k * Real.exp (-k * y)) (Set.Icc a b)).smul hg
  have hh_int : IntervalIntegrable h volume x b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.2.le]
    exact (hh_cont.mono (Set.Icc_subset_Icc hx.1.le le_rfl)).integrableOn_Icc
  have hh_sm : StronglyMeasurableAtFilter h (𝓝 x) :=
    (hh_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hh_ca : ContinuousAt h x :=
    hh_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hI : HasDerivAt (fun t ↦ ∫ y in t..b, h y) (-h x) x :=
    intervalIntegral.integral_hasDerivAt_left hh_int hh_sm hh_ca
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (k * Real.exp (k * x)) x := by
    simpa [mul_comm] using (((hasDerivAt_id x).const_mul k).exp)
  have heq := expKernelRight_eq_exp_smul b k g
  rw [heq]
  convert hexp.smul hI using 1
  have hF : Real.exp (k * x) • ∫ y in x..b, h y =
      ∫ y in x..b, (k * Real.exp (-k * (y - x))) • g y :=
    (congrFun heq x).symm
  rw [← smul_smul k (Real.exp (k * x)), hF]
  simp only [h, smul_neg, smul_smul]
  have hcancel : Real.exp (k * x) * (k * Real.exp (-k * x)) = k := by
    rw [mul_left_comm, ← Real.exp_add, show k * x + -k * x = 0 by ring, Real.exp_zero, mul_one]
  rw [hcancel, smul_sub]
  module

/-- Interior derivative of the left-looking exponential kernel integral `F₋ t = ∫ y in a..t,
(k * Real.exp (-k * (t - y))) • g y` for continuous `g` on `[a, b]` and `x ∈ (a, b)`:
`HasDerivAt F₋ (-k • (F₋ x - g x)) x`. -/
theorem hasDerivAt_expKernelLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b k : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ ∫ y in a..t, (k * Real.exp (-k * (t - y))) • g y)
      (-k • ((∫ y in a..x, (k * Real.exp (-k * (x - y))) • g y) - g x)) x := by
  let h : ℝ → E := fun y ↦ (k * Real.exp (k * y)) • g y
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    (by fun_prop : ContinuousOn (fun y : ℝ ↦ k * Real.exp (k * y)) (Set.Icc a b)).smul hg
  have hh_int : IntervalIntegrable h volume a x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1.le]
    exact (hh_cont.mono (Set.Icc_subset_Icc le_rfl hx.2.le)).integrableOn_Icc
  have hh_sm : StronglyMeasurableAtFilter h (𝓝 x) :=
    (hh_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hh_ca : ContinuousAt h x :=
    hh_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hI : HasDerivAt (fun t ↦ ∫ y in a..t, h y) (h x) x :=
    intervalIntegral.integral_hasDerivAt_right hh_int hh_sm hh_ca
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-k * t)) (-k * Real.exp (-k * x)) x := by
    simpa [mul_comm] using (((hasDerivAt_id x).const_mul (-k)).exp)
  have heq := expKernelLeft_eq_exp_smul a k g
  rw [heq]
  convert hexp.smul hI using 1
  have hF : Real.exp (-k * x) • ∫ y in a..x, h y =
      ∫ y in a..x, (k * Real.exp (-k * (x - y))) • g y :=
    (congrFun heq x).symm
  rw [← smul_smul (-k) (Real.exp (-k * x)), hF]
  simp only [h, smul_smul]
  have hcancel : Real.exp (-k * x) * (k * Real.exp (k * x)) = k := by
    rw [mul_left_comm, ← Real.exp_add, show -k * x + k * x = 0 by ring, Real.exp_zero, mul_one]
  rw [hcancel, smul_sub, neg_smul]
  module

end RenewalContractionAndKernels

end Papers.arxiv_2605_05430

end
