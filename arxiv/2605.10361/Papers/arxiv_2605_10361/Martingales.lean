module
/- Source paper attribution (adapted work):
   Adapted from David Beck-Tiefenbach et al. (https://arxiv.org/abs/2605.10361v1); copyright (c)
   2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2605.10361/README.md. -/
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2605_10361.Invariants
import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
/-!
# Stochastic Sandpiles on $\mathbb{Z}$: Martingales, Stabilization Time, and Second-Moment Bounds
Probabilistic and martingale framework for single-source stochastic sandpile stabilization on
$\mathbb{Z}$: finite-box dependence, measurability, the natural filtration and stopping time
`stabTime n`, $p$-toppling expectations, Abelian symmetry, conditional expectations along
leftmost-unstable dynamics, center-of-mass martingales, stabilization time, and $L^2$ bounds.
## Main declarations
* `sandpileStateFrom_eq_of_eqOn_box`, `sandpilePath`, `finite_range_sandpileConfig`,
  `finite_range_sandpileOdom`, `finite_range_sandpilePath`, `measurable_sandpileConfig`,
  `measurable_sandpileOdom`, `measurable_sandpilePath`, `measurable_stabTime`,
  `measurable_finalConfig`, `sandpileFiltration`, `sandpileFiltration_eq_comap_path`,
  `sandpileOdom_eq_sum_range`, `isStoppingTime_stabTime`.
* `toppleMeasure_apply_singleton`, `integral_toppleMeasure`,
  `sum_toppleWeight_mul_centerOfMassStep`, `sum_toppleWeight_mul_sqCenterOfMassStep`,
  `sum_toppleWeight_mul_centerOfMassStep_sq`, `identDistrib_toppleAt_comm`.
* `condExp_step_ae_eq`, `condExp_centerOfMass_succ_ae_eq`, `martingale_centerOfMass`,
  `condExp_sqCenterOfMass_succ_ae_eq`, `condExp_centerOfMass_diff_sq_ae_eq`,
  `condExp_centerOfMass_sq_succ_ae_eq`.
* `hatSqCenterOfMass`, `martingale_hatSqCenterOfMass`, `ae_lt_top_stabTime`,
  `toReal_lintegral_stabTime_le`, `lintegral_stabTime_le`, `integral_toReal_stabTime_le`,
  `hatSqCenterOfMassSq`, `martingale_hatSqCenterOfMassSq`,
  `integral_centerOfMass_finalConfig_sq_le`, `centerOfMassQuadVarDev`,
  `martingale_centerOfMassQuadVarDev`, `integral_centerOfMassQuadVarDev_sq_le`,
  `integral_hatSqCenterOfMass_sq_le`, `integral_hatSqCenterOfMass_final_sq_le`.
## Source correspondence
Corresponds to Sections 2–4 of `single-source-paper.tex`:
Section 2 symmetry (`identDistrib_toppleAt_comm`), `\label{eq:center-of-mass}`
(`condExp_centerOfMass_succ_ae_eq`, `martingale_centerOfMass`), line 145 (`ae_lt_top_stabTime`),
`\label{lem:stab-time-expectation}` (`condExp_sqCenterOfMass_succ_ae_eq`, `hatSqCenterOfMass`,
`martingale_hatSqCenterOfMass`, `toReal_lintegral_stabTime_le`, `lintegral_stabTime_le`,
`integral_toReal_stabTime_le`), `\label{lem:square-center-mass}` and
`\label{eq:squared_difference_CM}` (`condExp_centerOfMass_diff_sq_ae_eq`,
`condExp_centerOfMass_sq_succ_ae_eq`, `hatSqCenterOfMassSq`, `martingale_hatSqCenterOfMassSq`,
`integral_centerOfMass_finalConfig_sq_le`), and Section 4 second-moment bounds
(`integral_hatSqCenterOfMass_sq_le`, `integral_hatSqCenterOfMass_final_sq_le`,
`centerOfMassQuadVarDev`, `martingale_centerOfMassQuadVarDev`,
`integral_centerOfMassQuadVarDev_sq_le`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_10361

/-! ### Box Restriction, Finite Ranges, and Measurability -/

private lemma cIte_pos {α : Type*} {P : Prop} (h : P) {a b : α} :
    @ite α P (Classical.propDecidable P) a b = a :=
  @ite_eq_left_of_eq_true α P (Classical.propDecidable P) a b (eq_true h)

private lemma cIte_neg {α : Type*} {P : Prop} (h : ¬ P) {a b : α} :
    @ite α P (Classical.propDecidable P) a b = b :=
  @ite_eq_right_of_eq_false α P (Classical.propDecidable P) a b (eq_false h)

private lemma measurable_of_countable_domain {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma measurable_comp_of_countable_range {Ω δ β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace δ] [MeasurableSingletonClass δ] [MeasurableSpace β]
    {X : Ω → δ} (hX : Measurable[m] X) (hcnt : (Set.range X).Countable) (G : δ → β) :
    Measurable[m] (fun ω ↦ G (X ω)) := by
  intro s _
  have hpre : (fun ω ↦ G (X ω)) ⁻¹' s = X ⁻¹' (G ⁻¹' s ∩ Set.range X) := by ext ω; simp
  rw [hpre]; exact hX (hcnt.mono Set.inter_subset_right).measurableSet

private lemma finite_range_comp {Ω δ β : Type*} {X : Ω → δ} (hfin : (Set.range X).Finite)
    (G : δ → β) : (Set.range (fun ω ↦ G (X ω))).Finite :=
  (hfin.image G).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨X ω, ⟨ω, rfl⟩, rfl⟩)

private lemma integrable_of_measurable_of_finite_range {μ : Measure StackSpace}
    [IsProbabilityMeasure μ] {f : StackSpace → ℝ} (hm : Measurable f)
    (hfin : (Set.range f).Finite) : Integrable f μ := by
  let S : Finset ℝ := hfin.toFinset.image (fun x ↦ ‖x‖)
  have hSne : S.Nonempty := ⟨‖f (fun _ ↦ .none)‖,
    Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ⟨fun _ ↦ .none, rfl⟩)⟩
  refine Integrable.of_bound hm.aestronglyMeasurable (S.max' hSne) (Eventually.of_forall fun ω ↦ ?_)
  exact Finset.le_max' S _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ⟨ω, rfl⟩))

private lemma memLp_two_of_measurable_of_bound {μ : Measure StackSpace} [IsProbabilityMeasure μ]
    {f : StackSpace → ℝ} (hm : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2))

private lemma memLp_two_of_measurable_of_finite_range {μ : Measure StackSpace}
    [IsProbabilityMeasure μ] {f : StackSpace → ℝ} (hm : Measurable f)
    (hfin : (Set.range f).Finite) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (integrable_of_measurable_of_finite_range (hm.pow_const 2) (finite_range_comp hfin (· ^ 2)))

private noncomputable def extendBox (s : Finset (ℤ × ℕ)) (r : ↥s → ToppleInstr) : StackSpace :=
  fun c ↦ if hc : c ∈ s then r ⟨c, hc⟩ else .none

private lemma extendBox_restrict_eqOn (s : Finset (ℤ × ℕ)) (ω : StackSpace) :
    ∀ c ∈ s, extendBox s (fun q : ↥s ↦ ω q.1) c = ω c := fun c hc ↦ by simp [extendBox, hc]

private lemma measurable_box_restrict (s : Finset (ℤ × ℕ)) :
    Measurable (fun (ω : StackSpace) (q : ↥s) ↦ ω q.1) :=
  Measurable.of_eval fun q ↦ measurable_pi_apply q.1

private lemma finite_range_of_factors_box {β : Type*} (s : Finset (ℤ × ℕ)) (f : StackSpace → β)
    (h : ∀ ω, f ω = f (extendBox s (fun q : ↥s ↦ ω q.1))) : (Set.range f).Finite :=
  (Set.finite_range (fun r : ↥s → ToppleInstr ↦ f (extendBox s r))).subset
    (by rintro _ ⟨ω, rfl⟩; exact ⟨fun q ↦ ω q.1, (h ω).symm⟩)

private lemma measurable_of_factors_box {β : Type*} [MeasurableSpace β] (s : Finset (ℤ × ℕ))
    (f : StackSpace → β) (h : ∀ ω, f ω = f (extendBox s (fun q : ↥s ↦ ω q.1))) :
    Measurable f := by
  have hfac : f = (fun r : ↥s → ToppleInstr ↦ f (extendBox s r)) ∘
      (fun (ω : StackSpace) (q : ↥s) ↦ ω q.1) := funext h
  rw [hfac]; exact (measurable_of_countable_domain _).comp (measurable_box_restrict s)

/-- The iterative stabilization state `sandpileStateFrom (initialConfig n) k ω` depends only on
the values of `ω` on the finite box `Finset.Icc (-n : ℤ) n ×ˢ Finset.range k`. -/
theorem sandpileStateFrom_eq_of_eqOn_box (n k : ℕ) {ω₁ ω₂ : StackSpace}
    (h : ∀ c ∈ Finset.Icc (-n : ℤ) n ×ˢ Finset.range k, ω₁ c = ω₂ c) :
    sandpileStateFrom (initialConfig n) k ω₁ = sandpileStateFrom (initialConfig n) k ω₂ := by
  induction k with
  | zero => simp [sandpileStateFrom_zero]
  | succ k ih =>
    have hsub : ∀ c ∈ Finset.Icc (-n : ℤ) n ×ˢ Finset.range k, ω₁ c = ω₂ c := fun c hc ↦
      h c (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hc).1, Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_product.mp hc).2))⟩)
    rw [sandpileStateFrom_succ, sandpileStateFrom_succ, ih hsub]
    by_cases hs : IsStableConfig (sandpileConfig n k ω₂)
    · have hs' : IsStableConfig (sandpileStateFrom (initialConfig n) k ω₂).1 := by
        simpa [sandpileConfig_def] using hs
      rw [stepFrom_of_isStableConfig hs', stepFrom_of_isStableConfig hs']
    · have hs' : ¬ IsStableConfig (sandpileStateFrom (initialConfig n) k ω₂).1 := by
        simpa [sandpileConfig_def] using hs
      rw [stepFrom_of_not_isStableConfig hs', stepFrom_of_not_isStableConfig hs']
      have hc : (leftmostUnstable (sandpileConfig n k ω₂),
          sandpileOdom n k ω₂ (leftmostUnstable (sandpileConfig n k ω₂))) ∈
          Finset.Icc (-n : ℤ) n ×ˢ Finset.range (k + 1) :=
        Finset.mem_product.mpr ⟨leftmostUnstable_mem_Icc hs,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (sandpileOdom_le n k ω₂ _))⟩
      simp only [← sandpileConfig_def, ← sandpileOdom_def]; rw [h _ hc]

/-- Path of intermediate sandpile configurations `(η_0^{(n)}, …, η_k^{(n)})` up to step `k`. -/
noncomputable def sandpilePath (n k : ℕ) (ω : StackSpace) : Fin (k + 1) → (ℤ → ℕ) :=
  fun i ↦ sandpileConfig n i.1 ω

/-- Definitional unfolding of `sandpilePath`. -/
theorem sandpilePath_def (n k : ℕ) (ω : StackSpace) :
    sandpilePath n k ω = fun i : Fin (k + 1) ↦ sandpileConfig n i.1 ω := rfl

@[simp, grind =]
theorem sandpilePath_apply (n k : ℕ) (ω : StackSpace) (i : Fin (k + 1)) :
    sandpilePath n k ω i = sandpileConfig n i.1 ω := rfl

private lemma sandpileStateFrom_factor_box (n k : ℕ) (ω : StackSpace) :
    sandpileStateFrom (initialConfig n) k ω = sandpileStateFrom (initialConfig n) k
      (extendBox (Finset.Icc (-n : ℤ) n ×ˢ Finset.range k) (fun q ↦ ω q.1)) :=
  (sandpileStateFrom_eq_of_eqOn_box n k (extendBox_restrict_eqOn _ ω)).symm

private lemma sandpilePath_factor_box (n k : ℕ) (ω : StackSpace) :
    sandpilePath n k ω = sandpilePath n k
      (extendBox (Finset.Icc (-n : ℤ) n ×ˢ Finset.range k) (fun q ↦ ω q.1)) := by
  ext i v; simp only [sandpilePath_apply, sandpileConfig_def]
  rw [sandpileStateFrom_eq_of_eqOn_box n i.1 fun c hc ↦ (extendBox_restrict_eqOn _ ω c
    (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hc).1, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_product.mp hc).2)
        (Nat.lt_succ_iff.mp i.2))⟩)).symm]

/-- `sandpileStateFrom (initialConfig n) k` has finite range. -/
theorem finite_range_sandpileStateFrom (n k : ℕ) :
    (Set.range (sandpileStateFrom (initialConfig n) k)).Finite :=
  finite_range_of_factors_box _ _ (sandpileStateFrom_factor_box n k)

/-- `sandpileConfig n k` has finite range. -/
theorem finite_range_sandpileConfig (n k : ℕ) : (Set.range (sandpileConfig n k)).Finite :=
  finite_range_comp (finite_range_sandpileStateFrom n k) Prod.fst

/-- `sandpileOdom n k` has finite range. -/
theorem finite_range_sandpileOdom (n k : ℕ) : (Set.range (sandpileOdom n k)).Finite :=
  finite_range_comp (finite_range_sandpileStateFrom n k) Prod.snd

/-- `sandpilePath n k` has finite range. -/
theorem finite_range_sandpilePath (n k : ℕ) : (Set.range (sandpilePath n k)).Finite :=
  finite_range_of_factors_box _ _ (sandpilePath_factor_box n k)

/-- `sandpileConfig n k` is measurable. -/
theorem measurable_sandpileConfig (n k : ℕ) : Measurable (sandpileConfig n k) :=
  measurable_of_factors_box (Finset.Icc (-n : ℤ) n ×ˢ Finset.range k) (sandpileConfig n k)
    fun ω ↦ by simp only [sandpileConfig_def, ← sandpileStateFrom_factor_box n k]

/-- `sandpileOdom n k` is measurable. -/
theorem measurable_sandpileOdom (n k : ℕ) : Measurable (sandpileOdom n k) :=
  measurable_of_factors_box (Finset.Icc (-n : ℤ) n ×ˢ Finset.range k) (sandpileOdom n k)
    fun ω ↦ by simp only [sandpileOdom_def, ← sandpileStateFrom_factor_box n k]

/-- `sandpilePath n k` is measurable. -/
theorem measurable_sandpilePath (n k : ℕ) : Measurable (sandpilePath n k) :=
  measurable_of_factors_box _ _ (sandpilePath_factor_box n k)

/-- `ω ↦ centerOfMass (sandpileConfig n k ω)` is measurable. -/
theorem measurable_centerOfMass_sandpileConfig (n k : ℕ) :
    Measurable (fun ω ↦ centerOfMass (sandpileConfig n k ω)) :=
  measurable_comp_of_countable_range (measurable_sandpileConfig n k)
    (finite_range_sandpileConfig n k).countable centerOfMass

/-- `ω ↦ sqCenterOfMass (sandpileConfig n k ω)` is measurable. -/
theorem measurable_sqCenterOfMass_sandpileConfig (n k : ℕ) :
    Measurable (fun ω ↦ sqCenterOfMass (sandpileConfig n k ω)) :=
  measurable_comp_of_countable_range (measurable_sandpileConfig n k)
    (finite_range_sandpileConfig n k).countable sqCenterOfMass

/-- `ω ↦ centerOfMass (sandpileConfig n k ω)` is integrable under `sandpileMeasure`. -/
theorem integrable_centerOfMass_sandpileConfig {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    Integrable (fun ω ↦ centerOfMass (sandpileConfig n k ω)) (sandpileMeasure p hp0 hp1) :=
  integrable_of_measurable_of_finite_range (measurable_centerOfMass_sandpileConfig n k)
    (finite_range_comp (finite_range_sandpileConfig n k) centerOfMass)

/-- `ω ↦ centerOfMass (sandpileConfig n k ω)` lies in `L²(sandpileMeasure)`. -/
theorem memLp_two_centerOfMass_sandpileConfig {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    MemLp (fun ω ↦ centerOfMass (sandpileConfig n k ω)) 2 (sandpileMeasure p hp0 hp1) :=
  memLp_two_of_measurable_of_finite_range (measurable_centerOfMass_sandpileConfig n k)
    (finite_range_comp (finite_range_sandpileConfig n k) centerOfMass)

/-- `ω ↦ sqCenterOfMass (sandpileConfig n k ω)` is integrable under `sandpileMeasure`. -/
theorem integrable_sqCenterOfMass_sandpileConfig {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    Integrable (fun ω ↦ sqCenterOfMass (sandpileConfig n k ω)) (sandpileMeasure p hp0 hp1) :=
  integrable_of_measurable_of_finite_range (measurable_sqCenterOfMass_sandpileConfig n k)
    (finite_range_comp (finite_range_sandpileConfig n k) sqCenterOfMass)

/-- `ω ↦ sqCenterOfMass (sandpileConfig n k ω)` lies in `L²(sandpileMeasure)`. -/
theorem memLp_two_sqCenterOfMass_sandpileConfig {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    MemLp (fun ω ↦ sqCenterOfMass (sandpileConfig n k ω)) 2 (sandpileMeasure p hp0 hp1) :=
  memLp_two_of_measurable_of_finite_range (measurable_sqCenterOfMass_sandpileConfig n k)
    (finite_range_comp (finite_range_sandpileConfig n k) sqCenterOfMass)

private lemma measurableSet_isStableConfig : MeasurableSet {η : ℤ → ℕ | IsStableConfig η} := by
  have heq : {η : ℤ → ℕ | IsStableConfig η} = ⋂ v : ℤ, (fun η : ℤ → ℕ ↦ η v) ⁻¹' Set.Iic 1 := by
    ext η; simp [isStableConfig_iff]
  rw [heq]; exact MeasurableSet.iInter fun v ↦ (measurable_pi_apply v) measurableSet_Iic

private lemma measurableSet_stabTime_le (n k : ℕ) :
    MeasurableSet {ω : StackSpace | stabTime n ω ≤ (k : ℕ∞)} := by
  have hpre : {ω : StackSpace | stabTime n ω ≤ (k : ℕ∞)} =
      sandpileConfig n k ⁻¹' {η : ℤ → ℕ | IsStableConfig η} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, stabTime_le_coe_iff]
  rw [hpre]; exact (measurable_sandpileConfig n k) measurableSet_isStableConfig

/-- The stabilization stopping time `stabTime n : StackSpace → ℕ∞` is measurable. -/
theorem measurable_stabTime (n : ℕ) : Measurable (stabTime n) := by
  refine measurable_to_countable' fun m ↦ ?_
  cases m with
  | top =>
    have hpre : stabTime n ⁻¹' {⊤} = (⋃ k : ℕ, {ω | stabTime n ω ≤ (k : ℕ∞)})ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists, not_le]
      exact ⟨fun h k ↦ h ▸ WithTop.coe_lt_top k, fun h ↦ by
        by_contra hne; obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne; exact (h k).ne hk⟩
    rw [hpre]; exact (MeasurableSet.iUnion fun k ↦ measurableSet_stabTime_le n k).compl
  | coe k =>
    have hpre : stabTime n ⁻¹' {(k : ℕ∞)} =
        {ω | stabTime n ω ≤ (k : ℕ∞)} ∩ ⋂ j < k, {ω | stabTime n ω ≤ (j : ℕ∞)}ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      refine ⟨fun h ↦ ⟨h ▸ le_rfl, fun j hj ↦ by rw [h]; exact Nat.cast_lt.mpr hj⟩,
        fun ⟨hk, hj⟩ ↦ le_antisymm hk (not_lt.mp fun hlt ↦ ?_)⟩
      obtain ⟨j, hj'⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
      exact (hj j (Nat.cast_lt.mp (hj' ▸ hlt))).ne hj'
    rw [hpre]; exact (measurableSet_stabTime_le n k).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_stabTime_le n j).compl)

/-- The final configuration `finalConfig n : StackSpace → (ℤ → ℕ)` is measurable. -/
theorem measurable_finalConfig (n : ℕ) : Measurable (finalConfig n) := by
  intro s hs
  have hpre : finalConfig n ⁻¹' s =
      (stabTime n ⁻¹' {⊤} ∩ (fun _ : StackSpace ↦ (0 : ℤ → ℕ)) ⁻¹' s) ∪
        ⋃ k : ℕ, (stabTime n ⁻¹' {(k : ℕ∞)} ∩ sandpileConfig n k ⁻¹' s) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_iUnion]
    cases h : stabTime n ω with
    | top => have h0 : finalConfig n ω = 0 := by rw [finalConfig_def, h]; rfl
             simp [h0]
    | coe k => simp [finalConfig_of_stabTime_eq_coe h]
  rw [hpre]
  exact ((measurable_stabTime n (measurableSet_singleton ⊤)).inter (measurable_const hs)).union
    (MeasurableSet.iUnion fun k ↦ (measurable_stabTime n (measurableSet_singleton (k : ℕ∞))).inter
      ((measurable_sandpileConfig n k) hs))

/-- `finalConfig n` has countable range. -/
theorem countable_range_finalConfig (n : ℕ) : (Set.range (finalConfig n)).Countable := by
  have hsub : Set.range (finalConfig n) ⊆ insert 0 (⋃ k : ℕ, Set.range (sandpileConfig n k)) := by
    rintro _ ⟨ω, rfl⟩
    cases h : stabTime n ω with
    | top => left; rw [finalConfig_def, h]; rfl
    | coe k => right; exact Set.mem_iUnion.mpr ⟨k, ω, (finalConfig_of_stabTime_eq_coe h).symm⟩
  exact ((Set.countable_iUnion fun k ↦
    (finite_range_sandpileConfig n k).countable).insert 0).mono hsub

private lemma measurable_comp_finalConfig {β : Type*} [MeasurableSpace β] (n : ℕ)
    (f : (ℤ → ℕ) → β) : Measurable (fun ω ↦ f (finalConfig n ω)) :=
  measurable_comp_of_countable_range (measurable_finalConfig n) (countable_range_finalConfig n) f

/-- `ω ↦ leftBoundary (finalConfig n ω)` is measurable. -/
theorem measurable_leftBoundary_finalConfig (n : ℕ) :
    Measurable (fun ω ↦ leftBoundary (finalConfig n ω)) := measurable_comp_finalConfig n _

/-- `ω ↦ rightBoundary (finalConfig n ω)` is measurable. -/
theorem measurable_rightBoundary_finalConfig (n : ℕ) :
    Measurable (fun ω ↦ rightBoundary (finalConfig n ω)) := measurable_comp_finalConfig n _

/-- `ω ↦ holeVertex (finalConfig n ω)` is measurable. -/
theorem measurable_holeVertex_finalConfig (n : ℕ) :
    Measurable (fun ω ↦ holeVertex (finalConfig n ω)) := measurable_comp_finalConfig n _

/-- `ω ↦ centerOfMass (finalConfig n ω)` is measurable. -/
theorem measurable_centerOfMass_finalConfig (n : ℕ) :
    Measurable (fun ω ↦ centerOfMass (finalConfig n ω)) := measurable_comp_finalConfig n _

/-- `ω ↦ sqCenterOfMass (finalConfig n ω)` is measurable. -/
theorem measurable_sqCenterOfMass_finalConfig (n : ℕ) :
    Measurable (fun ω ↦ sqCenterOfMass (finalConfig n ω)) := measurable_comp_finalConfig n _

/-- `ω ↦ centerOfMass (finalConfig n ω)` is integrable under `sandpileMeasure`. -/
theorem integrable_centerOfMass_finalConfig {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Integrable (fun ω ↦ centerOfMass (finalConfig n ω)) (sandpileMeasure p hp0 hp1) :=
  Integrable.of_bound (measurable_centerOfMass_finalConfig n).aestronglyMeasurable
    ((n : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ abs_centerOfMass_finalConfig_le n ω)

/-- `ω ↦ centerOfMass (finalConfig n ω)` lies in `L²(sandpileMeasure)`. -/
theorem memLp_two_centerOfMass_finalConfig {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    MemLp (fun ω ↦ centerOfMass (finalConfig n ω)) 2 (sandpileMeasure p hp0 hp1) :=
  memLp_two_of_measurable_of_bound (measurable_centerOfMass_finalConfig n) ((n : ℝ) ^ 2)
    (abs_centerOfMass_finalConfig_le n)

/-- `ω ↦ sqCenterOfMass (finalConfig n ω)` is integrable under `sandpileMeasure`. -/
theorem integrable_sqCenterOfMass_finalConfig {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Integrable (fun ω ↦ sqCenterOfMass (finalConfig n ω)) (sandpileMeasure p hp0 hp1) :=
  Integrable.of_bound (measurable_sqCenterOfMass_finalConfig n).aestronglyMeasurable
    ((n : ℝ) ^ 3) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sqCenterOfMass_finalConfig_nonneg n ω)]
      exact sqCenterOfMass_finalConfig_le n ω)

/-! ### Natural Filtration and Stabilization Stopping Time -/

/-- Natural filtration `ℱ_k^{(n)} = σ(η_0^{(n)}, …, η_k^{(n)})` generated by the first `k` steps
of leftmost-unstable stabilization from `n δ_0`. -/
noncomputable def sandpileFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace StackSpace) where
  seq k := ⨆ j ≤ k, MeasurableSpace.comap (sandpileConfig n j) inferInstance
  mono' _ _ hij := biSup_mono fun _ hj ↦ le_trans hj hij
  le' _ := iSup₂_le fun j _ ↦ (measurable_sandpileConfig n j).comap_le

/-- Definitional unfolding of `sandpileFiltration`. -/
theorem sandpileFiltration_def (n k : ℕ) :
    sandpileFiltration n k =
      ⨆ j ≤ k, MeasurableSpace.comap (sandpileConfig n j) inferInstance := rfl

/-- `sandpileFiltration n k` equals the σ-algebra generated by the finite path `sandpilePath n k`.
-/
theorem sandpileFiltration_eq_comap_path (n k : ℕ) :
    sandpileFiltration n k = MeasurableSpace.comap (sandpilePath n k) inferInstance := by
  have hpi : (inferInstance : MeasurableSpace (Fin (k + 1) → (ℤ → ℕ))) =
      ⨆ i : Fin (k + 1), MeasurableSpace.comap (fun γ ↦ γ i) inferInstance := rfl
  rw [sandpileFiltration_def, hpi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  exact le_antisymm
    (iSup₂_le fun j hj ↦ le_iSup_of_le ⟨j, Nat.lt_succ_of_le hj⟩ (by rfl))
    (iSup_le fun i ↦ le_iSup₂_of_le i.1 (Nat.lt_succ_iff.mp i.2) (by rfl))

/-- `sandpilePath n k` is measurable with respect to `sandpileFiltration n k`. -/
theorem measurable_sandpilePath_sandpileFiltration (n k : ℕ) :
    Measurable[sandpileFiltration n k] (sandpilePath n k) := by
  rw [sandpileFiltration_eq_comap_path]; exact Measurable.of_comap_le le_rfl

/-- Explicit path representation of the odometer `sandpileOdom n k ω v` as a sum of indicators
over steps `j < k`. -/
theorem sandpileOdom_eq_sum_range (n k : ℕ) (ω : StackSpace) (v : ℤ) :
    sandpileOdom n k ω v =
      ∑ j ∈ Finset.range k,
        @ite _ (¬ IsStableConfig (sandpileConfig n j ω) ∧
            v = leftmostUnstable (sandpileConfig n j ω))
          (Classical.propDecidable _) 1 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases hs : IsStableConfig (sandpileConfig n k ω)
    · rw [sandpileOdom_succ_eq_self_of_isStable hs, cIte_neg (fun h ↦ h.1 hs), add_zero]
    · by_cases hv : v = leftmostUnstable (sandpileConfig n k ω)
      · rw [cIte_pos ⟨hs, hv⟩, sandpileOdom_succ,
          stepFrom_of_not_isStableConfig (by simpa [sandpileConfig_def] using hs)]
        simp only [sandpileOdom_def, sandpileConfig_def] at hv ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, hv]
      · rw [cIte_neg (fun h ↦ hv h.2), add_zero, sandpileOdom_succ,
          stepFrom_of_not_isStableConfig (by simpa [sandpileConfig_def] using hs)]
        simp only [sandpileOdom_def, sandpileConfig_def] at hv ⊢
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]

private noncomputable def pathOdom (k : ℕ) (γ : Fin (k + 1) → (ℤ → ℕ)) (v : ℤ) : ℕ :=
  ∑ j : Fin k,
    @ite _ (¬ IsStableConfig (γ j.castSucc) ∧ v = leftmostUnstable (γ j.castSucc))
      (Classical.propDecidable _) 1 0

private lemma pathOdom_sandpilePath (n k : ℕ) (ω : StackSpace) :
    pathOdom k (sandpilePath n k ω) = sandpileOdom n k ω := by
  funext v; rw [sandpileOdom_eq_sum_range, pathOdom]
  exact Fin.sum_univ_eq_sum_range (fun j ↦
    @ite _ (¬ IsStableConfig (sandpileConfig n j ω) ∧
      v = leftmostUnstable (sandpileConfig n j ω)) (Classical.propDecidable _) 1 0) k

private lemma measurable_comp_path {β : Type*} [MeasurableSpace β] (n k : ℕ)
    (f : (Fin (k + 1) → (ℤ → ℕ)) → β) :
    Measurable[sandpileFiltration n k] (fun ω ↦ f (sandpilePath n k ω)) :=
  measurable_comp_of_countable_range (measurable_sandpilePath_sandpileFiltration n k)
    (finite_range_sandpilePath n k).countable f

/-- `sandpileConfig n k` is `sandpileFiltration n k`-measurable. -/
theorem measurable_sandpileConfig_sandpileFiltration (n k : ℕ) :
    Measurable[sandpileFiltration n k] (sandpileConfig n k) :=
  measurable_comp_path n k (fun γ ↦ γ (Fin.last k))

/-- `sandpileOdom n k` is `sandpileFiltration n k`-measurable. -/
theorem measurable_sandpileOdom_sandpileFiltration (n k : ℕ) :
    Measurable[sandpileFiltration n k] (sandpileOdom n k) := by
  have heq : sandpileOdom n k = fun ω ↦ pathOdom k (sandpilePath n k ω) := by
    ext ω v; exact (pathOdom_sandpilePath n k ω).symm ▸ rfl
  rw [heq]; exact measurable_comp_path n k (pathOdom k)

/-- `ω ↦ centerOfMass (sandpileConfig n k ω)` is strongly `sandpileFiltration n k`-measurable. -/
theorem stronglyMeasurable_centerOfMass_sandpileFiltration (n k : ℕ) :
    StronglyMeasurable[sandpileFiltration n k] (fun ω ↦ centerOfMass (sandpileConfig n k ω)) :=
  (measurable_comp_path n k (fun γ ↦ centerOfMass (γ (Fin.last k)))).stronglyMeasurable

/-- `ω ↦ sqCenterOfMass (sandpileConfig n k ω)` is strongly `sandpileFiltration n k`-measurable.
-/
theorem stronglyMeasurable_sqCenterOfMass_sandpileFiltration (n k : ℕ) :
    StronglyMeasurable[sandpileFiltration n k] (fun ω ↦ sqCenterOfMass (sandpileConfig n k ω)) :=
  (measurable_comp_path n k (fun γ ↦ sqCenterOfMass (γ (Fin.last k)))).stronglyMeasurable

/-- The stabilization time `stabTime n` is a stopping time with respect to `sandpileFiltration n`.
-/
theorem isStoppingTime_stabTime (n : ℕ) : IsStoppingTime (sandpileFiltration n) (stabTime n) := by
  intro k
  have hpre : {ω : StackSpace | stabTime n ω ≤ (k : ℕ∞)} =
      sandpileConfig n k ⁻¹' {η : ℤ → ℕ | IsStableConfig η} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, stabTime_le_coe_iff]
  change MeasurableSet[sandpileFiltration n k] {ω : StackSpace | stabTime n ω ≤ (k : ℕ∞)}
  rw [hpre]; exact (measurable_sandpileConfig_sandpileFiltration n k) measurableSet_isStableConfig

/-! ### Topple Weights, Expectations, and Abelian Distributional Symmetry -/

/-- Measure of a singleton `{ι}` under `toppleMeasure p hp0 hp1`. -/
theorem toppleMeasure_apply_singleton (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ι : ToppleInstr) :
    toppleMeasure p hp0 hp1 {ι} = (toppleWeight p hp0 hp1 ι : ℝ≥0∞) := by
  rw [toppleMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ι),
    topplePMF_apply]

/-- Expectation under `toppleMeasure p hp0 hp1` as a weighted sum over `ToppleInstr`. -/
theorem integral_toppleMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ToppleInstr → ℝ) :
    ∫ ι, f ι ∂toppleMeasure p hp0 hp1 =
      ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * f ι := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [Measure.real_def, toppleMeasure_apply_singleton, ENNReal.coe_toReal, smul_eq_mul]

private lemma sum_toppleInstr_eq (g : ToppleInstr → ℝ) :
    ∑ ι : ToppleInstr, g ι = g .none + (g .left + (g .right + g .both)) := by
  have huniv : (Finset.univ : Finset ToppleInstr) = {.none, .left, .right, .both} := by
    ext x; cases x <;> simp
  rw [huniv]; simp only [Finset.mem_insert, Finset.mem_singleton, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, reduceCtorEq, or_self]

/-- Zero expected one-step change in center of mass under `toppleWeight`. -/
theorem sum_toppleWeight_mul_centerOfMassStep (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * centerOfMassStep ι = 0 := by
  rw [sum_toppleInstr_eq]; simp [toppleWeight_none, toppleWeight_left, toppleWeight_right,
    toppleWeight_both, centerOfMassStep_none, centerOfMassStep_left, centerOfMassStep_right,
    centerOfMassStep_both]

/-- Expected one-step change `2 * p` in square center of mass at any site `x : ℤ`. -/
theorem sum_toppleWeight_mul_sqCenterOfMassStep (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℤ) :
    ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * sqCenterOfMassStep x ι = 2 * p := by
  rw [sum_toppleInstr_eq]; simp [toppleWeight_none, toppleWeight_left, toppleWeight_right,
    toppleWeight_both, sqCenterOfMassStep_none, sqCenterOfMassStep_left, sqCenterOfMassStep_right,
    sqCenterOfMassStep_both]; ring

/-- Expected squared one-step change `2 * p * (1 - p)` in center of mass. -/
theorem sum_toppleWeight_mul_centerOfMassStep_sq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * centerOfMassStep ι ^ 2 =
      2 * p * (1 - p) := by
  rw [sum_toppleInstr_eq]; simp [toppleWeight_none, toppleWeight_left, toppleWeight_right,
    toppleWeight_both, centerOfMassStep_none, centerOfMassStep_left, centerOfMassStep_right,
    centerOfMassStep_both]; ring

/-- Abelian distributional symmetry of single-site topplings: for unstable vertices `x, y`
(`2 ≤ η x`, `2 ≤ η y`), toppling `x` then `y` using stack entries `(x, i)` and `(y, j)` has the
same distribution as toppling `y` then `x`. -/
theorem identDistrib_toppleAt_comm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {η : ℤ → ℕ} {x y : ℤ}
    (hx : 2 ≤ η x) (hy : 2 ≤ η y) (i j : ℕ) :
    IdentDistrib (fun ω ↦ toppleAt y (ω (y, j)) (toppleAt x (ω (x, i)) η))
      (fun ω ↦ toppleAt x (ω (x, i)) (toppleAt y (ω (y, j)) η))
      (sandpileMeasure p hp0 hp1) (sandpileMeasure p hp0 hp1) := by
  have heq : (fun ω : StackSpace ↦ toppleAt y (ω (y, j)) (toppleAt x (ω (x, i)) η)) =
      fun ω ↦ toppleAt x (ω (x, i)) (toppleAt y (ω (y, j)) η) :=
    funext fun ω ↦ toppleAt_comm hx hy (ω (x, i)) (ω (y, j))
  have hm_pair : Measurable (fun ω : StackSpace ↦ (ω (x, i), ω (y, j))) :=
    (measurable_pi_apply (x, i)).prodMk (measurable_pi_apply (y, j))
  have hm1 : Measurable (fun ω : StackSpace ↦
      toppleAt y (ω (y, j)) (toppleAt x (ω (x, i)) η)) :=
    (measurable_of_countable_domain
      (fun q : ToppleInstr × ToppleInstr ↦ toppleAt y q.2 (toppleAt x q.1 η))).comp hm_pair
  exact ⟨hm1.aemeasurable, (heq ▸ hm1).aemeasurable, by rw [heq]⟩

/-! ### Master Conditional Expectation and One-Step Martingale Identities -/

private def pathUsedCoords (k : ℕ) (γ : Fin (k + 1) → (ℤ → ℕ)) : Set (ℤ × ℕ) :=
  {q : ℤ × ℕ | q.2 < pathOdom k γ q.1}

private lemma pathOdom_le (k : ℕ) (γ : Fin (k + 1) → (ℤ → ℕ)) (v : ℤ) : pathOdom k γ v ≤ k := by
  rw [pathOdom]
  calc ∑ j : Fin k,
        @ite _ (¬ IsStableConfig (γ j.castSucc) ∧ v = leftmostUnstable (γ j.castSucc))
          (Classical.propDecidable _) 1 0
      ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ ↦ by
        by_cases h : ¬ IsStableConfig (γ j.castSucc) ∧ v = leftmostUnstable (γ j.castSucc)
        · rw [cIte_pos h]
        · rw [cIte_neg h]; omega
    _ = k := by simp

private lemma finite_pathUsedCoords (k : ℕ) (γ : Fin (k + 1) → (ℤ → ℕ)) :
    (pathUsedCoords k γ).Finite := by
  let S : Finset (ℤ × ℕ) :=
    (Finset.univ.image (fun j : Fin k ↦ leftmostUnstable (γ j.castSucc))) ×ˢ Finset.range k
  refine S.finite_toSet.subset fun q hq ↦ ?_
  rw [pathUsedCoords, Set.mem_ofPred_eq] at hq
  have hex : ∃ j : Fin k, q.1 = leftmostUnstable (γ j.castSucc) := by
    by_contra hnone; push Not at hnone
    have hz : pathOdom k γ q.1 = 0 := by
      rw [pathOdom]; exact Finset.sum_eq_zero fun j _ ↦ cIte_neg fun h ↦ hnone j h.2
    omega
  obtain ⟨j, hj⟩ := hex
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_image.mpr
    ⟨j, Finset.mem_univ j, hj.symm⟩,
    Finset.mem_range.mpr (lt_of_lt_of_le hq (pathOdom_le k γ q.1))⟩)

private lemma sandpilePath_eq_of_eqOn_pathUsedCoords {n k : ℕ} {γ : Fin (k + 1) → (ℤ → ℕ)}
    {ω₁ ω₂ : StackSpace} (h1 : sandpilePath n k ω₁ = γ)
    (heq : ∀ q ∈ pathUsedCoords k γ, ω₁ q = ω₂ q) : sandpilePath n k ω₂ = γ := by
  have hstate : ∀ m ≤ k,
      sandpileStateFrom (initialConfig n) m ω₂ = sandpileStateFrom (initialConfig n) m ω₁ := by
    intro m hm; induction m with
    | zero => simp [sandpileStateFrom_zero]
    | succ m ih =>
      rw [sandpileStateFrom_succ, sandpileStateFrom_succ, ih (Nat.le_of_succ_le hm)]
      by_cases hs : IsStableConfig (sandpileConfig n m ω₁)
      · have hs' : IsStableConfig (sandpileStateFrom (initialConfig n) m ω₁).1 := by
          simpa [sandpileConfig_def] using hs
        rw [stepFrom_of_isStableConfig hs', stepFrom_of_isStableConfig hs']
      · have hs' : ¬ IsStableConfig (sandpileStateFrom (initialConfig n) m ω₁).1 := by
          simpa [sandpileConfig_def] using hs
        rw [stepFrom_of_not_isStableConfig hs', stepFrom_of_not_isStableConfig hs']
        let v := leftmostUnstable (sandpileConfig n m ω₁); let r := sandpileOdom n m ω₁ v
        have hstep_odom : sandpileOdom n (m + 1) ω₁ v = r + 1 := by
          rw [sandpileOdom_succ, stepFrom_of_not_isStableConfig hs']
          simp [v, r, sandpileConfig_def, sandpileOdom_def]
        have hlt_odom : r < sandpileOdom n k ω₁ v := by
          have := sandpileOdom_mono (n := n) (ω := ω₁) hm v; omega
        have hmem : (v, r) ∈ pathUsedCoords k γ := by
          rw [pathUsedCoords, Set.mem_ofPred_eq, ← h1, pathOdom_sandpilePath]; exact hlt_odom
        simp only [← sandpileConfig_def, ← sandpileOdom_def]; rw [heq (v, r) hmem]
  rw [← h1]; ext i w; simp only [sandpilePath_apply, sandpileConfig_def]
  rw [hstate i.1 (Nat.lt_succ_iff.mp i.2)]

private lemma measurableSet_blockSigma_path_atom (n k : ℕ) (γ : Fin (k + 1) → (ℤ → ℕ)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun q (ω : StackSpace) ↦ ω q)
      (pathUsedCoords k γ)] {ω : StackSpace | sandpilePath n k ω = γ} := by
  let S := pathUsedCoords k γ; let Z : ℤ × ℕ → StackSpace → ToppleInstr := fun q ω ↦ ω q
  let E : Set StackSpace := {ω : StackSpace | sandpilePath n k ω = γ}
  let restr : StackSpace → (↥S → ToppleInstr) := fun ω q ↦ Z q.1 ω
  have hSfin : Finite S := (finite_pathUsedCoords k γ).to_subtype
  have hpre : E = restr ⁻¹' (restr '' E) := by
    ext ω₂; refine ⟨fun h2 ↦ ⟨ω₂, h2, rfl⟩, fun ⟨ω₁, h1, hrestr⟩ ↦
      sandpilePath_eq_of_eqOn_pathUsedCoords h1 fun q hq ↦ congr_fun hrestr ⟨q, hq⟩⟩
  change MeasurableSet[TauCeti.Probability.blockSigma Z S] E
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict, hpre]
  exact ⟨restr '' E, (Set.to_countable _).measurableSet, rfl⟩

private lemma condExp_step_atom_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ)
    (F : (ℤ → ℕ) → ToppleInstr → ℝ) (γ : Fin (k + 1) → (ℤ → ℕ)) :
    let E : Set StackSpace := {ω | sandpilePath n k ω = γ}
    let f : StackSpace → ℝ := fun ω ↦
      @ite _ (IsStableConfig (sandpileConfig n k ω)) (Classical.propDecidable _) 0
        (F (sandpileConfig n k ω) (ω (leftmostUnstable (sandpileConfig n k ω),
          sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω)))))
    let g : StackSpace → ℝ := fun ω ↦ if (k : ℕ∞) < stabTime n ω then
        ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * F (sandpileConfig n k ω) ι else 0
    ∫ ω in E, g ω ∂sandpileMeasure p hp0 hp1 = ∫ ω in E, f ω ∂sandpileMeasure p hp0 hp1 := by
  intro E f g; let η := γ (Fin.last k); let μ := sandpileMeasure p hp0 hp1
  have hE_meas : MeasurableSet E := measurable_sandpilePath n k (measurableSet_singleton γ)
  by_cases hstab : IsStableConfig η
  · have hg0 : Set.EqOn g (fun _ ↦ (0 : ℝ)) E := fun ω hω ↦ by
      have hc : sandpileConfig n k ω = η := congr_fun hω (Fin.last k)
      exact ite_eq_right_iff.mpr fun hk ↦ absurd (hc ▸ hstab) (coe_lt_stabTime_iff.mp hk)
    have hf0 : Set.EqOn f (fun _ ↦ (0 : ℝ)) E := fun ω hω ↦ by
      have hc : sandpileConfig n k ω = η := congr_fun hω (Fin.last k)
      dsimp only [f]; rw [hc, cIte_pos hstab]
    rw [setIntegral_congr_fun hE_meas hg0, setIntegral_congr_fun hE_meas hf0]
  · let c : ℤ × ℕ := (leftmostUnstable η, pathOdom k γ (leftmostUnstable η))
    let val := ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * F η ι
    have hg_eqOn : Set.EqOn g (fun _ ↦ val) E := fun ω hω ↦ by
      have hc : sandpileConfig n k ω = η := congr_fun hω (Fin.last k); dsimp only [g]
      rw [ite_eq_left_iff.mpr fun hk ↦ absurd (hc ▸ hstab) (fun h ↦ hk (coe_lt_stabTime_iff.mpr h)),
        hc]
    have hf_eqOn : Set.EqOn f (fun ω ↦ F η (ω c)) E := fun ω hω ↦ by
      have hc : sandpileConfig n k ω = η := congr_fun hω (Fin.last k)
      have ho : sandpileOdom n k ω = pathOdom k γ := by
        have hω' : sandpilePath n k ω = γ := hω
        simpa [hω'] using (pathOdom_sandpilePath n k ω).symm
      dsimp only [f]; rw [hc, ho, cIte_neg hstab]
    rw [setIntegral_congr_fun hE_meas hg_eqOn, setIntegral_const, smul_eq_mul,
      setIntegral_congr_fun hE_meas hf_eqOn, ← integral_indicator hE_meas]
    have hsplit_ind : E.indicator (fun ω ↦ F η (ω c)) =
        fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * F η (ω c) := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω]
    rw [hsplit_ind]; let Z : ℤ × ℕ → StackSpace → ToppleInstr := fun q ω ↦ ω q
    have hdisj : Disjoint (pathUsedCoords k γ) {c} := by
      rw [Set.disjoint_singleton_right, pathUsedCoords, Set.mem_ofPred_eq]; exact lt_irrefl _
    have hi_all : iIndepFun Z μ := by
      dsimp only [μ]; rw [sandpileMeasure_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi _
    have hind : IndepFun (E.indicator (fun _ ↦ (1 : ℝ))) (fun ω ↦ F η (ω c)) μ :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        (hi_all.precomp Subtype.val_injective) (fun q _ ↦ measurable_pi_apply q) hdisj
        (measurable_const.indicator (measurableSet_blockSigma_path_atom n k γ))
        ((measurable_of_countable_domain (F η)).comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton c)))
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
        (measurable_const.indicator hE_meas).aestronglyMeasurable
        ((measurable_of_countable_domain (F η)).comp (measurable_pi_apply c)).aestronglyMeasurable,
      integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
    congr 1
    have hmap : μ.map (fun ω : StackSpace ↦ ω c) = toppleMeasure p hp0 hp1 := by
      dsimp only [μ]; rw [sandpileMeasure_def]; exact Measure.infinitePi_map_eval _ c
    rw [← integral_map (measurable_pi_apply c).aemeasurable
      (measurable_of_countable_domain (F η)).aestronglyMeasurable, hmap, integral_toppleMeasure]

/-- Master conditional expectation identity along the leftmost-unstable step: conditioned on
`sandpileFiltration n k`, any observable `F (sandpileConfig n k ω) (ω (x_k, u_k(x_k)))` (zero when
already stable) integrates over the fresh toppling instruction `ω (x_k, u_k(x_k))` with
`toppleWeight p hp0 hp1`. -/
theorem condExp_step_ae_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ)
    (F : (ℤ → ℕ) → ToppleInstr → ℝ) :
    (sandpileMeasure p hp0 hp1)[fun ω ↦
        @ite _ (IsStableConfig (sandpileConfig n k ω)) (Classical.propDecidable _) 0
          (F (sandpileConfig n k ω) (ω (leftmostUnstable (sandpileConfig n k ω),
            sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω))))) |
        sandpileFiltration n k] =ᵐ[sandpileMeasure p hp0 hp1]
      fun ω ↦ if (k : ℕ∞) < stabTime n ω then
        ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * F (sandpileConfig n k ω) ι
      else 0 := by
  let μ := sandpileMeasure p hp0 hp1
  let f : StackSpace → ℝ := fun ω ↦
    @ite _ (IsStableConfig (sandpileConfig n k ω)) (Classical.propDecidable _) 0
      (F (sandpileConfig n k ω) (ω (leftmostUnstable (sandpileConfig n k ω),
        sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω)))))
  let g : StackSpace → ℝ := fun ω ↦ if (k : ℕ∞) < stabTime n ω then
      ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * F (sandpileConfig n k ω) ι else 0
  let s_box := Finset.Icc (-n : ℤ) n ×ˢ Finset.range (k + 1)
  have hf_fac : ∀ ω, f ω = f (extendBox s_box (fun q : ↥s_box ↦ ω q.1)) := fun ω ↦ by
    let ω' := extendBox s_box (fun q : ↥s_box ↦ ω q.1)
    have hst : sandpileStateFrom (initialConfig n) k ω =
        sandpileStateFrom (initialConfig n) k ω' :=
      sandpileStateFrom_eq_of_eqOn_box n k fun c hc ↦ (extendBox_restrict_eqOn s_box ω c
        (Finset.mem_product.mpr ⟨(Finset.mem_product.mp hc).1, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_product.mp hc).2))⟩)).symm
    have hc_eq : sandpileConfig n k ω = sandpileConfig n k ω' := by
      rw [sandpileConfig_def, sandpileConfig_def, hst]
    have ho_eq : sandpileOdom n k ω = sandpileOdom n k ω' := by
      rw [sandpileOdom_def, sandpileOdom_def, hst]
    dsimp only [f]; rw [hc_eq, ho_eq]
    by_cases hs : IsStableConfig (sandpileConfig n k ω')
    · rw [cIte_pos hs, cIte_pos hs]
    · have hmem : (leftmostUnstable (sandpileConfig n k ω'),
          sandpileOdom n k ω' (leftmostUnstable (sandpileConfig n k ω'))) ∈ s_box :=
        Finset.mem_product.mpr ⟨leftmostUnstable_mem_Icc hs,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (sandpileOdom_le n k ω' _))⟩
      rw [cIte_neg hs, cIte_neg hs, extendBox_restrict_eqOn s_box ω _ hmem]
  have hf_int : Integrable f μ := integrable_of_measurable_of_finite_range
    (measurable_of_factors_box s_box f hf_fac) (finite_range_of_factors_box s_box f hf_fac)
  let G : (ℤ → ℕ) → ℝ := fun η ↦ @ite _ (¬ IsStableConfig η) (Classical.propDecidable _)
      (∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * F η ι) 0
  have hg_eq : g = fun ω ↦ G (sandpileConfig n k ω) := by
    ext ω; dsimp only [g, G]; by_cases hk : (k : ℕ∞) < stabTime n ω
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, cIte_pos (coe_lt_stabTime_iff.mp hk)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        cIte_neg fun h ↦ hk (coe_lt_stabTime_iff.mpr h)]
  have hg_meas_fil : Measurable[sandpileFiltration n k] g := by
    rw [hg_eq]
    exact measurable_comp_of_countable_range (measurable_sandpilePath_sandpileFiltration n k)
      (finite_range_sandpilePath n k).countable (fun γ ↦ G (γ (Fin.last k)))
  have hg_int : Integrable g μ := integrable_of_measurable_of_finite_range
    (hg_meas_fil.mono ((sandpileFiltration n).le k) le_rfl)
    (by rw [hg_eq]; exact finite_range_comp (finite_range_sandpileConfig n k) G)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((sandpileFiltration n).le k) hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_meas_fil.stronglyMeasurable.aestronglyMeasurable).symm
  have hs_amb : MeasurableSet s := (sandpileFiltration n).le k s hs
  rcases (sandpileFiltration_eq_comap_path n k ▸ hs) with ⟨A, _, rfl⟩
  let hfin := (finite_range_sandpilePath n k).inter_of_right A; let T := hfin.toFinset
  let E : (Fin (k + 1) → (ℤ → ℕ)) → Set StackSpace := fun γ ↦ {ω | sandpilePath n k ω = γ}
  have hE_meas : ∀ γ, MeasurableSet (E γ) := fun γ ↦
    measurable_sandpilePath n k (measurableSet_singleton γ)
  have hpart (h : StackSpace → ℝ) :
      (sandpilePath n k ⁻¹' A).indicator h = ∑ γ ∈ T, (E γ).indicator h := by
    ext ω; rw [Finset.sum_apply]; by_cases hmem : sandpilePath n k ω ∈ A
    · have hγ : sandpilePath n k ω ∈ T := hfin.mem_toFinset.mpr ⟨hmem, ⟨ω, rfl⟩⟩
      rw [Set.indicator_of_mem (Set.mem_preimage.mpr hmem)]; symm
      refine (Finset.sum_eq_single (sandpilePath n k ω)
        (fun γ _ hne ↦ Set.indicator_of_notMem (by simp [E, hne.symm]) h)
        (fun hno ↦ (hno hγ).elim)).trans
        (Set.indicator_of_mem (show ω ∈ E (sandpilePath n k ω) from rfl) h)
    · simp only [Set.indicator_of_notMem (show ω ∉ sandpilePath n k ⁻¹' A from hmem)]
      symm; refine Finset.sum_eq_zero fun γ hγ ↦ Set.indicator_of_notMem
        (fun (hω : sandpilePath n k ω = γ) ↦ hmem ?_) h
      rw [hω]; exact (hfin.mem_toFinset.mp hγ).1
  have hsplit (h : StackSpace → ℝ) (hint : Integrable h μ) :
      ∫ ω in sandpilePath n k ⁻¹' A, h ω ∂μ = ∑ γ ∈ T, ∫ ω in E γ, h ω ∂μ := by
    rw [← integral_indicator hs_amb, hpart h]; simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun γ _ ↦ hint.indicator (hE_meas γ)]
    exact Finset.sum_congr rfl fun γ _ ↦ integral_indicator (hE_meas γ)
  rw [hsplit g hg_int, hsplit f hf_int]
  exact Finset.sum_congr rfl fun γ _ ↦ condExp_step_atom_eq hp0 hp1 n k F γ

private lemma condExp_add_step_ae_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n k : ℕ}
    (X : ℕ → StackSpace → ℝ) (F : (ℤ → ℕ) → ToppleInstr → ℝ)
    (hsm : StronglyMeasurable[sandpileFiltration n k] (X k))
    (hint_k : Integrable (X k) (sandpileMeasure p hp0 hp1))
    (hint_succ : Integrable (X (k + 1)) (sandpileMeasure p hp0 hp1))
    (hstep : ∀ ω, X (k + 1) ω - X k ω =
      @ite _ (IsStableConfig (sandpileConfig n k ω)) (Classical.propDecidable _) 0
        (F (sandpileConfig n k ω) (ω (leftmostUnstable (sandpileConfig n k ω),
          sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω)))))) :
    (sandpileMeasure p hp0 hp1)[X (k + 1) | sandpileFiltration n k] =ᵐ[sandpileMeasure p hp0 hp1]
      fun ω ↦ X k ω + if (k : ℕ∞) < stabTime n ω then
        ∑ ι : ToppleInstr, (toppleWeight p hp0 hp1 ι : ℝ) * F (sandpileConfig n k ω) ι
      else 0 := by
  let μ := sandpileMeasure p hp0 hp1
  have hsplit : X (k + 1) = X k + fun ω ↦ X (k + 1) ω - X k ω := by ext ω; simp
  have hcond_k : μ[X k | sandpileFiltration n k] = X k :=
    condExp_of_stronglyMeasurable ((sandpileFiltration n).le k) hsm hint_k
  have hcond_step := condExp_step_ae_eq hp0 hp1 n k F
  rw [← funext hstep] at hcond_step
  change μ[X (k + 1) | sandpileFiltration n k] =ᵐ[μ] _; rw [hsplit]
  refine (condExp_add hint_k (hint_succ.sub hint_k) _).trans ?_
  filter_upwards [hcond_step] with ω hω
  change μ[X k | sandpileFiltration n k] ω +
    μ[fun ω' ↦ X (k + 1) ω' - X k ω' | sandpileFiltration n k] ω = _
  rw [hcond_k, hω]

/-- Center-of-mass martingale conditional expectation (`\label{eq:center-of-mass}`):
`P[M_{k+1}^{(n)} | ℱ_k^{(n)}] = M_k^{(n)}` almost surely. -/
theorem condExp_centerOfMass_succ_ae_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    (sandpileMeasure p hp0 hp1)[fun ω ↦ centerOfMass (sandpileConfig n (k + 1) ω) |
        sandpileFiltration n k] =ᵐ[sandpileMeasure p hp0 hp1]
      fun ω ↦ centerOfMass (sandpileConfig n k ω) := by
  have h := condExp_add_step_ae_eq hp0 hp1
    (fun j ω ↦ centerOfMass (sandpileConfig n j ω)) (fun _ ι ↦ centerOfMassStep ι)
    (stronglyMeasurable_centerOfMass_sandpileFiltration n k)
    (integrable_centerOfMass_sandpileConfig hp0 hp1 n k)
    (integrable_centerOfMass_sandpileConfig hp0 hp1 n (k + 1)) (fun ω ↦ by
      by_cases hs : IsStableConfig (sandpileConfig n k ω)
      · rw [cIte_pos hs]; exact centerOfMass_sandpileConfig_succ_sub_of_isStable hs
      · rw [cIte_neg hs]; exact centerOfMass_sandpileConfig_succ_sub_of_not_isStable hs)
  filter_upwards [h] with ω hω
  simpa only [sum_toppleWeight_mul_centerOfMassStep, ite_self, add_zero] using hω

/-- The center-of-mass process `k ↦ centerOfMass (sandpileConfig n k ·)` is a martingale with
respect to `sandpileFiltration n` and `sandpileMeasure p hp0 hp1`. -/
theorem martingale_centerOfMass {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Martingale (fun k ω ↦ centerOfMass (sandpileConfig n k ω))
      (sandpileFiltration n) (sandpileMeasure p hp0 hp1) :=
  martingale_nat (stronglyMeasurable_centerOfMass_sandpileFiltration n)
    (integrable_centerOfMass_sandpileConfig hp0 hp1 n)
    (fun k ↦ (condExp_centerOfMass_succ_ae_eq hp0 hp1 n k).symm)

/-- Conditional drift of the square center of mass (`\label{eq:square-center}`):
`P[S_{k+1}^{(n)} | ℱ_k^{(n)}] = S_k^{(n)} + 2p · 1_{K_n > k}` almost surely. -/
theorem condExp_sqCenterOfMass_succ_ae_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    (sandpileMeasure p hp0 hp1)[fun ω ↦ sqCenterOfMass (sandpileConfig n (k + 1) ω) |
        sandpileFiltration n k] =ᵐ[sandpileMeasure p hp0 hp1]
      fun ω ↦ sqCenterOfMass (sandpileConfig n k ω) +
        2 * p * if (k : ℕ∞) < stabTime n ω then 1 else 0 := by
  have h := condExp_add_step_ae_eq hp0 hp1
    (fun j ω ↦ sqCenterOfMass (sandpileConfig n j ω))
    (fun η ι ↦ sqCenterOfMassStep (leftmostUnstable η) ι)
    (stronglyMeasurable_sqCenterOfMass_sandpileFiltration n k)
    (integrable_sqCenterOfMass_sandpileConfig hp0 hp1 n k)
    (integrable_sqCenterOfMass_sandpileConfig hp0 hp1 n (k + 1)) (fun ω ↦ by
      by_cases hs : IsStableConfig (sandpileConfig n k ω)
      · rw [cIte_pos hs]; exact sqCenterOfMass_sandpileConfig_succ_sub_of_isStable hs
      · rw [cIte_neg hs]; exact sqCenterOfMass_sandpileConfig_succ_sub_of_not_isStable hs)
  filter_upwards [h] with ω hω
  rw [hω]; simp only [sum_toppleWeight_mul_sqCenterOfMassStep]; split_ifs <;> ring

/-- Conditional quadratic variation increment (`\label{eq:squared_difference_CM}`):
`P[(M_{k+1}^{(n)} - M_k^{(n)})^2 | ℱ_k^{(n)}] = 2p(1-p) · 1_{K_n > k}` almost surely. -/
theorem condExp_centerOfMass_diff_sq_ae_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    (sandpileMeasure p hp0 hp1)[fun ω ↦
        (centerOfMass (sandpileConfig n (k + 1) ω) - centerOfMass (sandpileConfig n k ω)) ^ 2 |
        sandpileFiltration n k] =ᵐ[sandpileMeasure p hp0 hp1]
      fun ω ↦ 2 * p * (1 - p) * if (k : ℕ∞) < stabTime n ω then 1 else 0 := by
  have hstep : (fun ω ↦
        (centerOfMass (sandpileConfig n (k + 1) ω) - centerOfMass (sandpileConfig n k ω)) ^ 2) =
      fun ω ↦ @ite _ (IsStableConfig (sandpileConfig n k ω)) (Classical.propDecidable _) 0
          (centerOfMassStep (ω (leftmostUnstable (sandpileConfig n k ω),
            sandpileOdom n k ω (leftmostUnstable (sandpileConfig n k ω)))) ^ 2) := by
    ext ω; by_cases hs : IsStableConfig (sandpileConfig n k ω)
    · rw [cIte_pos hs, centerOfMass_sandpileConfig_succ_sub_of_isStable hs, zero_pow two_ne_zero]
    · rw [cIte_neg hs, centerOfMass_sandpileConfig_succ_sub_of_not_isStable hs]
  have hcond := condExp_step_ae_eq hp0 hp1 n k (fun _ ι ↦ centerOfMassStep ι ^ 2)
  simp only [sum_toppleWeight_mul_centerOfMassStep_sq] at hcond
  rw [hstep]; filter_upwards [hcond] with ω hω; rw [hω]; split_ifs <;> ring

/-- Conditional second moment of the center of mass:
`P[(M_{k+1}^{(n)})^2 | ℱ_k^{(n)}] = (M_k^{(n)})^2 + 2p(1-p) · 1_{K_n > k}` almost surely. -/
theorem condExp_centerOfMass_sq_succ_ae_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    (sandpileMeasure p hp0 hp1)[fun ω ↦ centerOfMass (sandpileConfig n (k + 1) ω) ^ 2 |
        sandpileFiltration n k] =ᵐ[sandpileMeasure p hp0 hp1]
      fun ω ↦ centerOfMass (sandpileConfig n k ω) ^ 2 +
        2 * p * (1 - p) * if (k : ℕ∞) < stabTime n ω then 1 else 0 := by
  let μ := sandpileMeasure p hp0 hp1
  let M : ℕ → StackSpace → ℝ := fun j ω ↦ centerOfMass (sandpileConfig n j ω)
  let D : StackSpace → ℝ := fun ω ↦ M (k + 1) ω - M k ω
  have hsplit : (fun ω ↦ M (k + 1) ω ^ 2) =
      (fun ω ↦ M k ω ^ 2) + ((fun ω ↦ D ω ^ 2) + (fun ω ↦ (2 * M k ω) * D ω)) := by
    ext ω; dsimp only [Pi.add_apply, D]; ring
  have hMk := memLp_two_centerOfMass_sandpileConfig hp0 hp1 n k
  have hD : MemLp D 2 μ := (memLp_two_centerOfMass_sandpileConfig hp0 hp1 n (k + 1)).sub hMk
  have hcross : Integrable (fun ω ↦ (2 * M k ω) * D ω) μ := (hMk.const_mul 2).integrable_mul hD
  have hcond_Mk : μ[fun ω ↦ M k ω ^ 2 | sandpileFiltration n k] = fun ω ↦ M k ω ^ 2 :=
    condExp_of_stronglyMeasurable ((sandpileFiltration n).le k)
      ((stronglyMeasurable_centerOfMass_sandpileFiltration n k).pow 2) hMk.integrable_sq
  have hcond_D : μ[D | sandpileFiltration n k] =ᵐ[μ] 0 := by
    refine (condExp_sub ((memLp_two_centerOfMass_sandpileConfig hp0 hp1 n (k + 1)).integrable
      one_le_two) (hMk.integrable one_le_two) _).trans ?_
    have h2 := condExp_of_stronglyMeasurable ((sandpileFiltration n).le k)
      (stronglyMeasurable_centerOfMass_sandpileFiltration n k) (hMk.integrable one_le_two)
    filter_upwards [condExp_centerOfMass_succ_ae_eq hp0 hp1 n k] with ω hω
    change μ[fun x ↦ M (k + 1) x | sandpileFiltration n k] ω -
      μ[M k | sandpileFiltration n k] ω = 0; rw [hω, h2, sub_self]
  have hcond_cross : μ[fun ω ↦ (2 * M k ω) * D ω | sandpileFiltration n k] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left
      ((stronglyMeasurable_centerOfMass_sandpileFiltration n k).const_mul 2)
      hcross (hD.integrable one_le_two)).trans ?_
    filter_upwards [hcond_D] with ω hω
    simpa [Pi.mul_apply, Pi.zero_apply] using congrArg ((2 * M k ω) * ·) hω
  change μ[fun ω ↦ M (k + 1) ω ^ 2 | sandpileFiltration n k] =ᵐ[μ] _; rw [hsplit]
  refine (condExp_add hMk.integrable_sq (hD.integrable_sq.add hcross) _).trans ?_
  filter_upwards [condExp_add hD.integrable_sq hcross (sandpileFiltration n k),
    condExp_centerOfMass_diff_sq_ae_eq hp0 hp1 n k, hcond_cross] with ω hadd hsq hcr
  change μ[fun ω' ↦ M k ω' ^ 2 | sandpileFiltration n k] ω +
    μ[(fun ω' ↦ D ω' ^ 2) + (fun ω' ↦ (2 * M k ω') * D ω') | sandpileFiltration n k] ω = _
  rw [hcond_Mk, hadd]
  change _ + (μ[fun ω' ↦ D ω' ^ 2 | sandpileFiltration n k] ω +
    μ[fun ω' ↦ (2 * M k ω') * D ω' | sandpileFiltration n k] ω) = _
  rw [hsq, hcr, Pi.zero_apply, add_zero]

/-! ### Compensated Martingales, Stabilization Time, and Second-Moment Bounds -/

private lemma stronglyMeasurable_indicator_lt_stabTime {n l k : ℕ} (hlk : l ≤ k) :
    StronglyMeasurable[sandpileFiltration n k]
      (fun ω ↦ if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) := by
  have hset : MeasurableSet[sandpileFiltration n k] {ω : StackSpace | (l : ℕ∞) < stabTime n ω} := by
    have hcompl : {ω : StackSpace | (l : ℕ∞) < stabTime n ω} =
        {ω : StackSpace | stabTime n ω ≤ (l : ℕ∞)}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hcompl]; exact ((sandpileFiltration n).mono hlk _ (isStoppingTime_stabTime n l)).compl
  have heq : {ω : StackSpace | (l : ℕ∞) < stabTime n ω}.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0 := by
    ext ω; by_cases h : (l : ℕ∞) < stabTime n ω <;> simp [h]
  rw [← heq]; exact stronglyMeasurable_const.indicator hset

private lemma integrable_indicator_lt_stabTime {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n l : ℕ) :
    Integrable (fun ω ↦ if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0)
      (sandpileMeasure p hp0 hp1) :=
  Integrable.of_bound ((stronglyMeasurable_indicator_lt_stabTime (n := n) (l := l) (k := l)
    le_rfl).mono ((sandpileFiltration n).le l)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)

private lemma integrable_sum_indicator_lt_stabTime {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    Integrable (fun ω ↦ ∑ l ∈ Finset.range k, if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0)
      (sandpileMeasure p hp0 hp1) :=
  integrable_finsetSum _ fun l _ ↦ integrable_indicator_lt_stabTime hp0 hp1 n l

private lemma martingale_sub_const_mul_stabTime_ind {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} {X : ℕ → StackSpace → ℝ} (c : ℝ)
    (hsm : ∀ k, StronglyMeasurable[sandpileFiltration n k] (X k))
    (hint : ∀ k, Integrable (X k) (sandpileMeasure p hp0 hp1))
    (hcond : ∀ k,
      (sandpileMeasure p hp0 hp1)[X (k + 1) | sandpileFiltration n k] =ᵐ[sandpileMeasure p hp0 hp1]
        fun ω ↦ X k ω + c * if (k : ℕ∞) < stabTime n ω then 1 else 0) :
    Martingale (fun k ω ↦ X k ω - c * ∑ l ∈ Finset.range k,
        if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0)
      (sandpileFiltration n) (sandpileMeasure p hp0 hp1) := by
  let μ := sandpileMeasure p hp0 hp1
  have hsm_sum (k : ℕ) : StronglyMeasurable[sandpileFiltration n k] (fun ω ↦
      c * ∑ l ∈ Finset.range k, if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) :=
    (Finset.stronglyMeasurable_fun_sum _ fun l hl ↦ stronglyMeasurable_indicator_lt_stabTime
      (l := l) (Nat.le_of_lt (Finset.mem_range.mp hl))).const_mul c
  refine martingale_nat (fun k ↦ (hsm k).sub (hsm_sum k)) (fun k ↦
    (hint k).sub ((integrable_sum_indicator_lt_stabTime hp0 hp1 n k).const_mul c)) fun k ↦ ?_
  have hcond_ind : μ[fun ω ↦ c * ∑ l ∈ Finset.range (k + 1),
      if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0 | sandpileFiltration n k] =
      fun ω ↦ c * ∑ l ∈ Finset.range (k + 1),
        if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0 :=
    condExp_of_stronglyMeasurable ((sandpileFiltration n).le k)
      ((Finset.stronglyMeasurable_fun_sum _ fun l hl ↦ stronglyMeasurable_indicator_lt_stabTime
        (l := l) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).const_mul c)
      ((integrable_sum_indicator_lt_stabTime hp0 hp1 n (k + 1)).const_mul c)
  symm; refine (condExp_sub (hint (k + 1)) ((integrable_sum_indicator_lt_stabTime hp0 hp1 n
    (k + 1)).const_mul c) (sandpileFiltration n k)).trans ?_
  filter_upwards [hcond k] with ω hω
  change μ[X (k + 1) | sandpileFiltration n k] ω -
    μ[fun ω' ↦ c * ∑ l ∈ Finset.range (k + 1),
      if (l : ℕ∞) < stabTime n ω' then (1 : ℝ) else 0 | sandpileFiltration n k] ω =
    X k ω - c * ∑ l ∈ Finset.range k, if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0
  rw [hω, hcond_ind]; dsimp only; rw [Finset.sum_range_succ]; ring

/-- Compensated square center-of-mass process
`\hat{S}_k^{(n)} = S_k^{(n)} - 2p ∑_{l < k} 1_{K_n > l}`. -/
noncomputable def hatSqCenterOfMass (n : ℕ) (p : ℝ) (k : ℕ) (ω : StackSpace) : ℝ :=
  sqCenterOfMass (sandpileConfig n k ω) -
    2 * p * ∑ l ∈ Finset.range k, (if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0)

/-- Definitional unfolding of `hatSqCenterOfMass`. -/
theorem hatSqCenterOfMass_def (n : ℕ) (p : ℝ) (k : ℕ) (ω : StackSpace) :
    hatSqCenterOfMass n p k ω = sqCenterOfMass (sandpileConfig n k ω) -
      2 * p * ∑ l ∈ Finset.range k, (if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) := rfl

@[simp, grind =]
theorem hatSqCenterOfMass_zero (n : ℕ) (p : ℝ) (ω : StackSpace) :
    hatSqCenterOfMass n p 0 ω = 0 := by simp [hatSqCenterOfMass_def, sqCenterOfMass_initialConfig]

private lemma stronglyMeasurable_hatSqCenterOfMass (n : ℕ) (p : ℝ) (k : ℕ) :
    StronglyMeasurable[sandpileFiltration n k] (hatSqCenterOfMass n p k) :=
  (stronglyMeasurable_sqCenterOfMass_sandpileFiltration n k).sub
    ((Finset.stronglyMeasurable_fun_sum _ fun l hl ↦ stronglyMeasurable_indicator_lt_stabTime
      (l := l) (Nat.le_of_lt (Finset.mem_range.mp hl))).const_mul (2 * p))

/-- `hatSqCenterOfMass n p` is a martingale with respect to `sandpileFiltration n` and
`sandpileMeasure p hp0 hp1`. -/
theorem martingale_hatSqCenterOfMass {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Martingale (hatSqCenterOfMass n p) (sandpileFiltration n) (sandpileMeasure p hp0 hp1) :=
  martingale_sub_const_mul_stabTime_ind hp0 hp1 (2 * p)
    (stronglyMeasurable_sqCenterOfMass_sandpileFiltration n)
    (integrable_sqCenterOfMass_sandpileConfig hp0 hp1 n)
    (condExp_sqCenterOfMass_succ_ae_eq hp0 hp1 n)

private noncomputable def driftAux (n : ℕ) (p : ℝ) (k : ℕ) (ω : StackSpace) : ℝ :=
  (n : ℝ) ^ 3 - sqCenterOfMass (sandpileConfig n k ω) -
    2 * p * ∑ l ∈ Finset.range k, (if stabTime n ω ≤ (l : ℕ∞) then (1 : ℝ) else 0)

private lemma driftAux_add_eq (n : ℕ) (p : ℝ) (k : ℕ) (ω : StackSpace) :
    driftAux n p k ω + 2 * p * (k : ℝ) = (n : ℝ) ^ 3 - hatSqCenterOfMass n p k ω := by
  have hcongr : ∀ l ∈ Finset.range k, (if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) +
      (if stabTime n ω ≤ (l : ℕ∞) then (1 : ℝ) else 0) = 1 := fun l _ ↦ by
    by_cases h : (l : ℕ∞) < stabTime n ω
    · simp [h, not_le_of_gt h]
    · simp [h, le_of_not_gt h]
  have hsum : (∑ l ∈ Finset.range k, if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) +
      (∑ l ∈ Finset.range k, if stabTime n ω ≤ (l : ℕ∞) then (1 : ℝ) else 0) = (k : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hcongr]; simp
  have hmul : 2 * p * (∑ l ∈ Finset.range k, if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) +
      2 * p * (∑ l ∈ Finset.range k, if stabTime n ω ≤ (l : ℕ∞) then (1 : ℝ) else 0) =
      2 * p * (k : ℝ) := by rw [← mul_add, hsum]
  dsimp only [driftAux]; rw [hatSqCenterOfMass_def]; linarith

private lemma martingale_driftAux_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Martingale (fun k ω ↦ driftAux n p k ω + 2 * p * (k : ℝ))
      (sandpileFiltration n) (sandpileMeasure p hp0 hp1) := by
  have heq : (fun k ω ↦ driftAux n p k ω + 2 * p * (k : ℝ)) =
      fun k ω ↦ (n : ℝ) ^ 3 - hatSqCenterOfMass n p k ω :=
    funext fun k ↦ funext (driftAux_add_eq n p k)
  rw [heq]; exact (martingale_const (sandpileFiltration n) (sandpileMeasure p hp0 hp1)
    ((n : ℝ) ^ 3)).sub (martingale_hatSqCenterOfMass hp0 hp1 n)

private lemma stoppedValue_driftAux_nonneg (n : ℕ) (p : ℝ) (m : ℕ) (ω : StackSpace) :
    0 ≤ stoppedValue (driftAux n p)
      (fun ω' ↦ (minStoppingTime (stabTime n) m ω' : ℕ∞)) ω := by
  rw [stoppedValue_minStoppingTime]; dsimp only [driftAux]
  have hzero : ∑ l ∈ Finset.range (minStoppingTime (stabTime n) m ω),
      (if stabTime n ω ≤ (l : ℕ∞) then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have hlt : (l : ℕ∞) < stabTime n ω := lt_of_lt_of_le
        ((Nat.cast_lt.mpr (Finset.mem_range.mp hl)).trans_eq (coe_minStoppingTime _ _ _))
        (min_le_left _ _)
      simp [not_le_of_gt hlt]
  rw [hzero, mul_zero, sub_zero, sub_nonneg]; exact sqCenterOfMass_sandpileConfig_le n _ ω

private lemma integral_driftAux_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∫ ω, driftAux n p 0 ω ∂sandpileMeasure p hp0 hp1 = (n : ℝ) ^ 3 := by
  have heq : driftAux n p 0 = fun _ ↦ (n : ℝ) ^ 3 := by
    ext ω; simp [driftAux, sqCenterOfMass_initialConfig]
  rw [heq, integral_const, probReal_univ, one_smul]

/-- Almost-sure finiteness of the stabilization time `stabTime n` for `0 < p ≤ 1`. -/
theorem ae_lt_top_stabTime {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∀ᵐ ω ∂sandpileMeasure p hp0.le hp1, stabTime n ω < ⊤ :=
  (martingale_driftAux_add hp0.le hp1 n).supermartingale.ae_lt_top_of_drift (by positivity)
    (isStoppingTime_stabTime n) (fun m ↦ Eventually.of_forall (stoppedValue_driftAux_nonneg n p m))

/-- Lebesgue integral bound `∫⁻ ω, stabTime n ω ∂P ≤ ENNReal.ofReal (n^3 / (2p))` for
`0 < p ≤ 1`. -/
theorem lintegral_stabTime_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∫⁻ ω, (stabTime n ω : ℝ≥0∞) ∂sandpileMeasure p hp0.le hp1 ≤
      ENNReal.ofReal ((n : ℝ) ^ 3 / (2 * p)) := by
  have h := (martingale_driftAux_add hp0.le hp1 n).supermartingale.lintegral_stoppingTime_le
    (by positivity) (isStoppingTime_stabTime n)
    (fun m ↦ Eventually.of_forall (stoppedValue_driftAux_nonneg n p m))
  rw [integral_driftAux_zero] at h; simpa only [div_eq_inv_mul] using h

/-- Expected stabilization-time upper bound (`\label{lem:stab-time-expectation}`):
`(∫⁻ ω, stabTime n ω ∂P).toReal ≤ n^3 / (2p)` for `0 < p ≤ 1`. -/
theorem toReal_lintegral_stabTime_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    (∫⁻ ω, (stabTime n ω : ℝ≥0∞) ∂sandpileMeasure p hp0.le hp1).toReal ≤
      (n : ℝ) ^ 3 / (2 * p) :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_stabTime_le hp0 hp1 n)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The real-valued stabilization time `ω ↦ (stabTime n ω : ℝ≥0∞).toReal` is integrable under
`sandpileMeasure p hp0.le hp1` for `0 < p ≤ 1`. -/
theorem integrable_toReal_stabTime {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    Integrable (fun ω ↦ (stabTime n ω : ℝ≥0∞).toReal) (sandpileMeasure p hp0.le hp1) := by
  let μ := sandpileMeasure p hp0.le hp1
  have hm : Measurable (fun ω ↦ (stabTime n ω : ℝ≥0∞)) :=
    (measurable_of_countable_domain fun m : ℕ∞ ↦ (m : ℝ≥0∞)).comp (measurable_stabTime n)
  refine ⟨hm.ennreal_toReal.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
  have heq : (∫⁻ ω, ‖(stabTime n ω : ℝ≥0∞).toReal‖ₑ ∂μ) = ∫⁻ ω, (stabTime n ω : ℝ≥0∞) ∂μ := by
    refine lintegral_congr_ae ?_; filter_upwards [ae_lt_top_stabTime hp0 hp1 n] with ω hω
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENat.toENNReal_lt_top.mpr hω).ne]
  rw [heq]; exact (lintegral_stabTime_le hp0 hp1 n).trans_lt ENNReal.ofReal_lt_top

/-- Expected stabilization-time upper bound (`\label{lem:stab-time-expectation}`) in Bochner
integral form: `∫ ω, (stabTime n ω : ℝ≥0∞).toReal ∂P ≤ n^3 / (2p)` for `0 < p ≤ 1`. -/
theorem integral_toReal_stabTime_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∫ ω, (stabTime n ω : ℝ≥0∞).toReal ∂sandpileMeasure p hp0.le hp1 ≤ (n : ℝ) ^ 3 / (2 * p) := by
  let μ := sandpileMeasure p hp0.le hp1
  have heq : ∫ ω, (stabTime n ω : ℝ≥0∞).toReal ∂μ =
      (∫⁻ ω, (stabTime n ω : ℝ≥0∞) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (integrable_toReal_stabTime hp0 hp1 n).aestronglyMeasurable]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top_stabTime hp0 hp1 n] with ω hω
    exact ENNReal.ofReal_toReal (ENat.toENNReal_lt_top.mpr hω).ne
  rw [heq]; exact toReal_lintegral_stabTime_le hp0 hp1 n

private lemma sum_range_indicator_lt_stabTime_eq_minStoppingTime (n k : ℕ) (ω : StackSpace) :
    ∑ l ∈ Finset.range k, (if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) =
      (minStoppingTime (stabTime n) k ω : ℝ) := by
  have h1 : (Finset.range k).filter (fun l : ℕ ↦ (l : ℕ∞) < stabTime n ω) =
      Finset.range (minStoppingTime (stabTime n) k ω) := by
    ext l
    have hlt_min : (l : ℕ∞) < stabTime n ω ∧ l < k ↔ l < minStoppingTime (stabTime n) k ω := by
      rw [← Nat.cast_lt (α := ℕ∞) (m := l) (n := minStoppingTime (stabTime n) k ω),
        coe_minStoppingTime, lt_min_iff, Nat.cast_lt, and_comm]
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, ← hlt_min, and_comm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, h1, Finset.card_range]

/-- When `stabTime n ω ≤ k`, the indicator sum over `l < k` equals `(stabTime n ω : ℝ≥0∞).toReal`.
-/
theorem sum_range_indicator_lt_stabTime_eq_toReal_of_le {n k : ℕ} {ω : StackSpace}
    (hk : stabTime n ω ≤ k) :
    ∑ l ∈ Finset.range k, (if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) =
      (stabTime n ω : ℝ≥0∞).toReal := by
  have hne : stabTime n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hk
  rw [sum_range_indicator_lt_stabTime_eq_minStoppingTime, minStoppingTime_of_le hk,
    ← ENat.natCast_toNat hne, ENat.toENNReal_coe, ENNReal.toReal_natCast]; rfl

/-- Compensated squared center-of-mass process
`\hat{M}_k^{(n)} = (M_k^{(n)})^2 - 2p(1-p) ∑_{l < k} 1_{K_n > l}`. -/
noncomputable def hatSqCenterOfMassSq (n : ℕ) (p : ℝ) (k : ℕ) (ω : StackSpace) : ℝ :=
  centerOfMass (sandpileConfig n k ω) ^ 2 -
    2 * p * (1 - p) * ∑ l ∈ Finset.range k, (if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0)

/-- Definitional unfolding of `hatSqCenterOfMassSq`. -/
theorem hatSqCenterOfMassSq_def (n : ℕ) (p : ℝ) (k : ℕ) (ω : StackSpace) :
    hatSqCenterOfMassSq n p k ω = centerOfMass (sandpileConfig n k ω) ^ 2 -
      2 * p * (1 - p) * ∑ l ∈ Finset.range k,
        (if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) := rfl

@[simp, grind =]
theorem hatSqCenterOfMassSq_zero (n : ℕ) (p : ℝ) (ω : StackSpace) :
    hatSqCenterOfMassSq n p 0 ω = 0 := by simp [hatSqCenterOfMassSq_def, centerOfMass_initialConfig]

/-- `hatSqCenterOfMassSq n p` is a martingale with respect to `sandpileFiltration n` and
`sandpileMeasure p hp0 hp1`. -/
theorem martingale_hatSqCenterOfMassSq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Martingale (hatSqCenterOfMassSq n p) (sandpileFiltration n) (sandpileMeasure p hp0 hp1) :=
  martingale_sub_const_mul_stabTime_ind hp0 hp1 (2 * p * (1 - p))
    (fun k ↦ (stronglyMeasurable_centerOfMass_sandpileFiltration n k).pow 2)
    (fun k ↦ (memLp_two_centerOfMass_sandpileConfig hp0 hp1 n k).integrable_sq)
    (condExp_centerOfMass_sq_succ_ae_eq hp0 hp1 n)

private lemma measurable_stopped_centerOfMass_sq (n m : ℕ) :
    Measurable
      (fun ω ↦ centerOfMass (sandpileConfig n (minStoppingTime (stabTime n) m ω) ω) ^ 2) := by
  have hm_τ := measurable_minStoppingTime (isStoppingTime_stabTime n) m; intro s hs
  have hpre : (fun ω ↦ centerOfMass (sandpileConfig n (minStoppingTime (stabTime n) m ω) ω) ^ 2) ⁻¹'
      s = ⋃ j ≤ m, (minStoppingTime (stabTime n) m ⁻¹' {j}) ∩
        ((fun ω ↦ centerOfMass (sandpileConfig n j ω) ^ 2) ⁻¹' s) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hω ↦ ⟨minStoppingTime (stabTime n) m ω, minStoppingTime_le _ m ω, rfl, hω⟩,
      fun ⟨j, _, hj, hω⟩ ↦ by rwa [hj]⟩
  rw [hpre]; exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    (hm_τ (measurableSet_singleton j)).inter
      (((measurable_centerOfMass_sandpileConfig n j).pow_const 2) hs)

/-- Second-moment bound for the final center of mass (`\label{lem:square-center-mass}`): for
`0 < p ≤ 1`, `∫ ω, centerOfMass (finalConfig n ω) ^ 2 ∂P ≤ (1 - p) * n ^ 3`. -/
theorem integral_centerOfMass_finalConfig_sq_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∫ ω, centerOfMass (finalConfig n ω) ^ 2 ∂sandpileMeasure p hp0.le hp1 ≤
      (1 - p) * (n : ℝ) ^ 3 := by
  let μ := sandpileMeasure p hp0.le hp1
  let X : ℕ → StackSpace → ℝ := fun m ω ↦
    centerOfMass (sandpileConfig n (minStoppingTime (stabTime n) m ω) ω) ^ 2
  have hX_bnd : ∀ m ω, ‖X m ω‖ ≤ (n : ℝ) ^ 4 := fun m ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_centerOfMass_sandpileConfig_le n _ ω) 2).trans_eq
      (by ring)
  have hX_le : ∀ m : ℕ, ∫ ω, X m ω ∂μ ≤ (1 - p) * (n : ℝ) ^ 3 := fun m ↦ by
    have host := (martingale_hatSqCenterOfMassSq hp0.le hp1 n).integral_stoppedValue_min_eq
      (isStoppingTime_stabTime n) m
    have h0 : ∫ ω, hatSqCenterOfMassSq n p 0 ω ∂μ = 0 := by simp [hatSqCenterOfMassSq_zero]
    have hstop : stoppedValue (hatSqCenterOfMassSq n p)
        (fun ω ↦ (minStoppingTime (stabTime n) m ω : ℕ∞)) =
        fun ω ↦ X m ω - 2 * p * (1 - p) * (minStoppingTime (stabTime n) m ω : ℝ) := by
      ext ω; rw [stoppedValue_minStoppingTime, hatSqCenterOfMassSq_def]
      rw [Finset.sum_congr rfl fun l hl ↦ ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le
        ((Nat.cast_lt.mpr (Finset.mem_range.mp hl)).trans_eq (coe_minStoppingTime _ _ _))
        (min_le_left _ _)) h]; simp [X]
    have hX_int : Integrable (X m) μ := Integrable.of_bound
      (measurable_stopped_centerOfMass_sq n m).aestronglyMeasurable ((n : ℝ) ^ 4)
      (Eventually.of_forall (hX_bnd m))
    have hτ_int : Integrable (fun ω ↦
        2 * p * (1 - p) * (minStoppingTime (stabTime n) m ω : ℝ)) μ :=
      (integrable_minStoppingTime (isStoppingTime_stabTime n) m).const_mul _
    rw [h0, hstop, integral_sub hX_int hτ_int, integral_const_mul] at host
    have hτ_le := (martingale_driftAux_add hp0.le hp1 n).supermartingale.integral_minStoppingTime_le
      (by positivity) (isStoppingTime_stabTime n)
      (Eventually.of_forall (stoppedValue_driftAux_nonneg n p m))
    rw [integral_driftAux_zero] at hτ_le
    calc ∫ ω, X m ω ∂μ
        = 2 * p * (1 - p) * ∫ ω, (minStoppingTime (stabTime n) m ω : ℝ) ∂μ := by linarith
      _ ≤ 2 * p * (1 - p) * ((2 * p)⁻¹ * (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hτ_le (by nlinarith [hp0.le, hp1])
      _ = (1 - p) * (n : ℝ) ^ 3 := by field_simp [hp0.ne']
  have hX_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun m ↦ X m ω) atTop (𝓝 (centerOfMass (finalConfig n ω) ^ 2)) := by
    filter_upwards [ae_lt_top_stabTime hp0 hp1 n] with ω hω
    let k := (stabTime n ω).toNat; have hk : (k : ℕ∞) = stabTime n ω := ENat.natCast_toNat hω.ne
    refine tendsto_atTop_of_eventually_const (i₀ := k) fun m hm ↦ ?_
    dsimp only [X]; rw [minStoppingTime_of_le (hk ▸ Nat.cast_le.mpr hm),
      finalConfig_of_stabTime_eq_coe hk.symm]
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ ↦ (n : ℝ) ^ 4)
    (fun m ↦ (measurable_stopped_centerOfMass_sq n m).aestronglyMeasurable) (integrable_const _)
    (fun m ↦ Eventually.of_forall (hX_bnd m)) hX_lim) (Eventually.of_forall hX_le)

/-- Compensated quadratic-variation deviation martingale
`W_k^{(n)} = ∑_{l < k} ((M_{l+1}^{(n)} - M_l^{(n)})^2 - 2p(1-p) 1_{K_n > l})`. -/
noncomputable def centerOfMassQuadVarDev (n : ℕ) (p : ℝ) (k : ℕ) (ω : StackSpace) : ℝ :=
  ∑ l ∈ Finset.range k,
    ((centerOfMass (sandpileConfig n (l + 1) ω) - centerOfMass (sandpileConfig n l ω)) ^ 2 -
      2 * p * (1 - p) * if (l : ℕ∞) < stabTime n ω then 1 else 0)

/-- Definitional unfolding of `centerOfMassQuadVarDev`. -/
theorem centerOfMassQuadVarDev_def (n : ℕ) (p : ℝ) (k : ℕ) (ω : StackSpace) :
    centerOfMassQuadVarDev n p k ω =
      ∑ l ∈ Finset.range k,
        ((centerOfMass (sandpileConfig n (l + 1) ω) - centerOfMass (sandpileConfig n l ω)) ^ 2 -
          2 * p * (1 - p) * if (l : ℕ∞) < stabTime n ω then 1 else 0) := rfl

@[simp, grind =]
theorem centerOfMassQuadVarDev_zero (n : ℕ) (p : ℝ) (ω : StackSpace) :
    centerOfMassQuadVarDev n p 0 ω = 0 := by simp [centerOfMassQuadVarDev_def]

private lemma stronglyMeasurable_centerOfMassQuadVarDev (n : ℕ) (p : ℝ) (k : ℕ) :
    StronglyMeasurable[sandpileFiltration n k] (centerOfMassQuadVarDev n p k) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun l hl ↦ ?_
  have hlk : l + 1 ≤ k := Finset.mem_range.mp hl
  have hM1 := (stronglyMeasurable_centerOfMass_sandpileFiltration n (l + 1)).mono
    ((sandpileFiltration n).mono hlk)
  have hM0 := (stronglyMeasurable_centerOfMass_sandpileFiltration n l).mono
    ((sandpileFiltration n).mono (Nat.le_of_succ_le hlk))
  exact ((hM1.sub hM0).pow 2).sub ((stronglyMeasurable_indicator_lt_stabTime (l := l)
    (Nat.le_of_succ_le hlk)).const_mul (2 * p * (1 - p)))

private lemma integrable_centerOfMassQuadVarDev_term {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n l : ℕ) :
    Integrable (fun ω ↦
      (centerOfMass (sandpileConfig n (l + 1) ω) - centerOfMass (sandpileConfig n l ω)) ^ 2 -
        2 * p * (1 - p) * if (l : ℕ∞) < stabTime n ω then 1 else 0)
      (sandpileMeasure p hp0 hp1) :=
  ((memLp_two_centerOfMass_sandpileConfig hp0 hp1 n (l + 1)).sub
    (memLp_two_centerOfMass_sandpileConfig hp0 hp1 n l)).integrable_sq.sub
    ((integrable_indicator_lt_stabTime hp0 hp1 n l).const_mul (2 * p * (1 - p)))

/-- `centerOfMassQuadVarDev n p` is a martingale with respect to `sandpileFiltration n` and
`sandpileMeasure p hp0 hp1`. -/
theorem martingale_centerOfMassQuadVarDev {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Martingale (centerOfMassQuadVarDev n p) (sandpileFiltration n) (sandpileMeasure p hp0 hp1) := by
  let μ := sandpileMeasure p hp0 hp1
  refine martingale_nat (stronglyMeasurable_centerOfMassQuadVarDev n p) (fun k ↦
    integrable_finsetSum _ fun l _ ↦ integrable_centerOfMassQuadVarDev_term hp0 hp1 n l)
    fun k ↦ ?_
  have hsplit : centerOfMassQuadVarDev n p (k + 1) = centerOfMassQuadVarDev n p k + fun ω ↦
      (centerOfMass (sandpileConfig n (k + 1) ω) - centerOfMass (sandpileConfig n k ω)) ^ 2 -
        2 * p * (1 - p) * if (k : ℕ∞) < stabTime n ω then 1 else 0 := by
    ext ω; simp only [Pi.add_apply, centerOfMassQuadVarDev_def, Finset.sum_range_succ]
  have hcond_W : μ[centerOfMassQuadVarDev n p k | sandpileFiltration n k] =
      centerOfMassQuadVarDev n p k :=
    condExp_of_stronglyMeasurable ((sandpileFiltration n).le k)
      (stronglyMeasurable_centerOfMassQuadVarDev n p k)
      (integrable_finsetSum _ fun l _ ↦ integrable_centerOfMassQuadVarDev_term hp0 hp1 n l)
  have hint_sq := ((memLp_two_centerOfMass_sandpileConfig hp0 hp1 n (k + 1)).sub
    (memLp_two_centerOfMass_sandpileConfig hp0 hp1 n k)).integrable_sq
  have hint_ind := (integrable_indicator_lt_stabTime hp0 hp1 n k).const_mul (2 * p * (1 - p))
  have hcond_ind : μ[fun ω ↦ 2 * p * (1 - p) * if (k : ℕ∞) < stabTime n ω then 1 else 0 |
      sandpileFiltration n k] =
      fun ω ↦ 2 * p * (1 - p) * if (k : ℕ∞) < stabTime n ω then 1 else 0 :=
    condExp_of_stronglyMeasurable ((sandpileFiltration n).le k)
      ((stronglyMeasurable_indicator_lt_stabTime le_rfl).const_mul _) hint_ind
  have hcond_term : μ[fun ω ↦ (centerOfMass (sandpileConfig n (k + 1) ω) -
      centerOfMass (sandpileConfig n k ω)) ^ 2 -
      2 * p * (1 - p) * if (k : ℕ∞) < stabTime n ω then 1 else 0 |
      sandpileFiltration n k] =ᵐ[μ] 0 := by
    refine (condExp_sub hint_sq hint_ind (sandpileFiltration n k)).trans ?_
    filter_upwards [condExp_centerOfMass_diff_sq_ae_eq hp0 hp1 n k] with ω hω
    change μ[fun ω' ↦ (centerOfMass (sandpileConfig n (k + 1) ω') -
        centerOfMass (sandpileConfig n k ω')) ^ 2 | sandpileFiltration n k] ω -
      μ[fun ω' ↦ 2 * p * (1 - p) * if (k : ℕ∞) < stabTime n ω' then 1 else 0 |
        sandpileFiltration n k] ω = 0
    rw [hω, hcond_ind, sub_self]
  symm; rw [hsplit]
  refine (condExp_add (integrable_finsetSum _ fun l _ ↦
    integrable_centerOfMassQuadVarDev_term hp0 hp1 n l)
    (integrable_centerOfMassQuadVarDev_term hp0 hp1 n k) _).trans ?_
  filter_upwards [hcond_term] with ω hω
  change μ[centerOfMassQuadVarDev n p k | sandpileFiltration n k] ω +
    μ[fun ω' ↦ (centerOfMass (sandpileConfig n (k + 1) ω') -
      centerOfMass (sandpileConfig n k ω')) ^ 2 -
      2 * p * (1 - p) * if (k : ℕ∞) < stabTime n ω' then 1 else 0 |
      sandpileFiltration n k] ω = centerOfMassQuadVarDev n p k ω
  rw [hcond_W, hω, Pi.zero_apply, add_zero]

private lemma martingale_integral_sq_eq_sum_diff_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} {M : ℕ → StackSpace → ℝ}
    (hM : Martingale M (sandpileFiltration n) (sandpileMeasure p hp0 hp1))
    (hM0 : ∀ ω, M 0 ω = 0)
    (hL2 : ∀ j, MemLp (fun ω ↦ M (j + 1) ω - M j ω) 2 (sandpileMeasure p hp0 hp1)) (k : ℕ) :
    ∫ ω, M k ω ^ 2 ∂sandpileMeasure p hp0 hp1 =
      ∑ j ∈ Finset.range k, ∫ ω, (M (j + 1) ω - M j ω) ^ 2 ∂sandpileMeasure p hp0 hp1 := by
  let μ := sandpileMeasure p hp0 hp1
  let ξ : ℕ → ℕ → StackSpace → ℝ := fun _ j ω ↦ M (j + 1) ω - M j ω
  have hmda : IsMartingaleDiffArray ξ (fun _ ↦ sandpileFiltration n) (fun _ ↦ k) (fun _ ↦ μ) :=
    isMartingaleDiffArray_iff.mpr fun _ j _ ↦
      ⟨(hM.stronglyAdapted (j + 1)).sub
          ((hM.stronglyAdapted j).mono ((sandpileFiltration n).mono (Nat.le_succ j))),
        hL2 j, (hM.integrable (j + 1)).sub (hM.integrable j), by
        refine (condExp_sub (hM.integrable (j + 1)) (hM.integrable j) _).trans ?_
        have h2 : μ[M j | sandpileFiltration n j] = M j :=
          condExp_of_stronglyMeasurable ((sandpileFiltration n).le j)
            (hM.stronglyAdapted j) (hM.integrable j)
        filter_upwards [hM.condExp_ae_eq (Nat.le_succ j)] with ω hω
        change μ[M (j + 1) | sandpileFiltration n j] ω - μ[M j | sandpileFiltration n j] ω = 0
        rw [hω, h2, sub_self]⟩
  have hid := hmda.integral_sum_sq_eq 0
  have hsum_eq : (fun ω ↦ (∑ j ∈ Finset.range k, ξ 0 j ω) ^ 2) = fun ω ↦ M k ω ^ 2 := by
    ext ω; dsimp only [ξ]; rw [Finset.sum_range_sub (fun j ↦ M j ω) k, hM0 ω, sub_zero]
  have hrpv : rowPredictableQuadVar ξ (fun _ ↦ sandpileFiltration n) (fun _ ↦ k) (fun _ ↦ μ) 0 =
      fun ω ↦ ∑ j ∈ Finset.range k, μ[fun ω' ↦ ξ 0 j ω' ^ 2 | sandpileFiltration n j] ω :=
    funext fun ω ↦ rowPredictableQuadVar_def ξ (fun _ ↦ sandpileFiltration n)
      (fun _ ↦ k) (fun _ ↦ μ) 0 ω
  rw [hsum_eq, hrpv] at hid; rw [hid, integral_finsetSum _ fun _ _ ↦ integrable_condExp]
  exact Finset.sum_congr rfl fun j _ ↦ integral_condExp ((sandpileFiltration n).le j)

/-- `centerOfMassQuadVarDev n p k` lies in `L²(sandpileMeasure p hp0 hp1)`. -/
theorem memLp_two_centerOfMassQuadVarDev {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    MemLp (centerOfMassQuadVarDev n p k) 2 (sandpileMeasure p hp0 hp1) := by
  let μ := sandpileMeasure p hp0 hp1
  refine memLp_finsetSum _ fun l _ ↦ ?_
  have hD_sq := memLp_two_of_measurable_of_bound (μ := μ)
    (((measurable_centerOfMass_sandpileConfig n (l + 1)).sub
      (measurable_centerOfMass_sandpileConfig n l)).pow_const 2) 1 fun ω ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_centerOfMass_succ_sub_le n l ω) 2).trans_eq
      (one_pow 2)
  have hm : Measurable (fun ω ↦ 2 * p * (1 - p) *
      if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) :=
    ((stronglyMeasurable_indicator_lt_stabTime (n := n) (l := l) (k := l) le_rfl).mono
      ((sandpileFiltration n).le l)).measurable.const_mul _
  exact hD_sq.sub (memLp_two_of_measurable_of_bound (μ := μ) hm 2 fun ω ↦ by
    split_ifs <;> rw [abs_of_nonneg (by nlinarith)] <;> nlinarith)

/-- Second-moment bound `∫ ω, (W_k^{(n)})^2 ∂P ≤ 4k` for `centerOfMassQuadVarDev`. -/
theorem integral_centerOfMassQuadVarDev_sq_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    ∫ ω, centerOfMassQuadVarDev n p k ω ^ 2 ∂sandpileMeasure p hp0 hp1 ≤ 4 * (k : ℝ) := by
  let μ := sandpileMeasure p hp0 hp1
  have hL2 : ∀ j, MemLp (fun ω ↦
      centerOfMassQuadVarDev n p (j + 1) ω - centerOfMassQuadVarDev n p j ω) 2 μ := fun j ↦
    (memLp_two_centerOfMassQuadVarDev hp0 hp1 n (j + 1)).sub
      (memLp_two_centerOfMassQuadVarDev hp0 hp1 n j)
  rw [martingale_integral_sq_eq_sum_diff_sq hp0 hp1 (martingale_centerOfMassQuadVarDev hp0 hp1 n)
    (centerOfMassQuadVarDev_zero n p) hL2 k]
  calc ∑ j ∈ Finset.range k,
        ∫ ω, (centerOfMassQuadVarDev n p (j + 1) ω - centerOfMassQuadVarDev n p j ω) ^ 2 ∂μ
      ≤ ∑ _j ∈ Finset.range k, (4 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        refine (integral_mono_ae (hL2 j).integrable_sq (integrable_const (4 : ℝ))
          (Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
        dsimp only; rw [centerOfMassQuadVarDev_def, centerOfMassQuadVarDev_def,
          Finset.sum_range_succ, add_sub_cancel_left]
        have h2 : (centerOfMass (sandpileConfig n (j + 1) ω) -
            centerOfMass (sandpileConfig n j ω)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
            (abs_centerOfMass_succ_sub_le n j ω) 2).trans_eq (one_pow 2)
        have h3 : 0 ≤ 2 * p * (1 - p) * (if (j : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) := by
          split_ifs <;> nlinarith
        have h4 : 2 * p * (1 - p) * (if (j : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) ≤ 2 := by
          split_ifs <;> nlinarith
        have hnn := sq_nonneg (centerOfMass (sandpileConfig n (j + 1) ω) -
          centerOfMass (sandpileConfig n j ω))
        have habs : |(centerOfMass (sandpileConfig n (j + 1) ω) -
            centerOfMass (sandpileConfig n j ω)) ^ 2 -
            2 * p * (1 - p) * (if (j : ℕ∞) < stabTime n ω then (1 : ℝ) else 0)| ≤ 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)
    _ = 4 * (k : ℝ) := by simp [mul_comm]

/-- Second-moment bound for the compensated square center-of-mass martingale:
`∫ ω, (hatSqCenterOfMass n p k ω)^2 ∂P ≤ (2n + 3)^2 * n^3 / (2p)` for `0 < p ≤ 1`. -/
theorem integral_hatSqCenterOfMass_sq_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n k : ℕ) :
    ∫ ω, hatSqCenterOfMass n p k ω ^ 2 ∂sandpileMeasure p hp0.le hp1 ≤
      (2 * (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ 3 / (2 * p) := by
  let μ := sandpileMeasure p hp0.le hp1
  have hS_meas : ∀ j, Measurable (hatSqCenterOfMass n p j) := fun j ↦
    ((stronglyMeasurable_hatSqCenterOfMass n p j).mono ((sandpileFiltration n).le j)).measurable
  have hstep_eq (j : ℕ) (ω : StackSpace) :
      hatSqCenterOfMass n p (j + 1) ω - hatSqCenterOfMass n p j ω =
        (sqCenterOfMass (sandpileConfig n (j + 1) ω) - sqCenterOfMass (sandpileConfig n j ω)) -
          2 * p * if (j : ℕ∞) < stabTime n ω then (1 : ℝ) else 0 := by
    rw [hatSqCenterOfMass_def, hatSqCenterOfMass_def, Finset.sum_range_succ]; ring
  have hL2 : ∀ j, MemLp (fun ω ↦ hatSqCenterOfMass n p (j + 1) ω - hatSqCenterOfMass n p j ω)
      2 μ := fun j ↦ memLp_two_of_measurable_of_bound ((hS_meas (j + 1)).sub (hS_meas j))
    (2 * (n : ℝ) + 3) fun ω ↦ by
      rw [hstep_eq j ω]
      have h2 : |2 * p * (if (j : ℕ∞) < stabTime n ω then (1 : ℝ) else 0)| ≤ 2 := by
        split_ifs <;> [rw [mul_one, abs_of_nonneg (by positivity)]; simp]; linarith
      exact (abs_sub _ _).trans (by linarith [abs_sqCenterOfMass_succ_sub_le n j ω])
  rw [martingale_integral_sq_eq_sum_diff_sq hp0.le hp1
    (martingale_hatSqCenterOfMass hp0.le hp1 n) (hatSqCenterOfMass_zero n p) hL2 k]
  have hterm_le (j : ℕ) :
      ∫ ω, (hatSqCenterOfMass n p (j + 1) ω - hatSqCenterOfMass n p j ω) ^ 2 ∂μ ≤
        (2 * (n : ℝ) + 3) ^ 2 *
          ∫ ω, (if (j : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hL2 j).integrable_sq ((integrable_indicator_lt_stabTime hp0.le hp1
      n j).const_mul _) (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [hstep_eq j ω]
    by_cases hlt : (j : ℕ∞) < stabTime n ω
    · simp only [hlt, ↓reduceIte, mul_one]
      have h2p : |2 * p| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
      have htri := (abs_sub _ _).trans (add_le_add (abs_sqCenterOfMass_succ_sub_le n j ω) h2p)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    · have hs : IsStableConfig (sandpileConfig n j ω) := stabTime_le_coe_iff.mp (not_lt.mp hlt)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, mul_zero, sub_zero,
        sqCenterOfMass_sandpileConfig_succ_sub_of_isStable hs, zero_pow two_ne_zero, mul_zero]
  have hτ_le := (martingale_driftAux_add hp0.le hp1 n).supermartingale.integral_minStoppingTime_le
    (by positivity) (isStoppingTime_stabTime n)
    (Eventually.of_forall (stoppedValue_driftAux_nonneg n p k))
  rw [integral_driftAux_zero] at hτ_le
  calc ∑ j ∈ Finset.range k,
        ∫ ω, (hatSqCenterOfMass n p (j + 1) ω - hatSqCenterOfMass n p j ω) ^ 2 ∂μ
      ≤ ∑ j ∈ Finset.range k, (2 * (n : ℝ) + 3) ^ 2 *
          ∫ ω, (if (j : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) ∂μ :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = (2 * (n : ℝ) + 3) ^ 2 * ∫ ω, (minStoppingTime (stabTime n) k ω : ℝ) ∂μ := by
        rw [← Finset.mul_sum, ← integral_finsetSum _
          fun j _ ↦ integrable_indicator_lt_stabTime hp0.le hp1 n j]
        congr 1; exact integral_congr_ae (Eventually.of_forall
          (sum_range_indicator_lt_stabTime_eq_minStoppingTime n k))
    _ ≤ (2 * (n : ℝ) + 3) ^ 2 * ((2 * p)⁻¹ * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hτ_le (sq_nonneg _)
    _ = (2 * (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ 3 / (2 * p) := by ring

private lemma lintegral_hatSqCenterOfMass_final_sq_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((sqCenterOfMass (finalConfig n ω) -
        2 * p * (stabTime n ω : ℝ≥0∞).toReal) ^ 2) ∂sandpileMeasure p hp0.le hp1 ≤
      ENNReal.ofReal ((2 * (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ 3 / (2 * p)) := by
  let μ := sandpileMeasure p hp0.le hp1
  let f : ℕ → StackSpace → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (hatSqCenterOfMass n p k ω ^ 2)
  let g : StackSpace → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal ((sqCenterOfMass (finalConfig n ω) - 2 * p * (stabTime n ω : ℝ≥0∞).toReal) ^ 2)
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦
    (((stronglyMeasurable_hatSqCenterOfMass n p k).mono
      ((sandpileFiltration n).le k)).measurable.pow_const 2).ennreal_ofReal
  have hbound : ∀ k, ∫⁻ ω, f k ω ∂μ ≤
      ENNReal.ofReal ((2 * (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ 3 / (2 * p)) := fun k ↦ by
    have hm_sum : Measurable (fun ω ↦ 2 * p *
        ∑ l ∈ Finset.range k, if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) :=
      (((Finset.stronglyMeasurable_fun_sum _ fun l hl ↦ stronglyMeasurable_indicator_lt_stabTime
        (l := l) (Nat.le_of_lt (Finset.mem_range.mp hl))).const_mul (2 * p)).mono
        ((sandpileFiltration n).le k)).measurable
    have hsum := memLp_two_of_measurable_of_bound (μ := μ) hm_sum (2 * (k : ℝ)) fun ω ↦ by
      have hs_nn : 0 ≤ ∑ l ∈ Finset.range k,
          if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      have hs_le : (∑ l ∈ Finset.range k,
          if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0) ≤ (k : ℝ) :=
        calc (∑ l ∈ Finset.range k, if (l : ℕ∞) < stabTime n ω then (1 : ℝ) else 0)
            ≤ ∑ _l ∈ Finset.range k, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = k := by simp
      rw [abs_of_nonneg (mul_nonneg (by positivity) hs_nn)]; nlinarith
    have hint : Integrable (fun ω ↦ hatSqCenterOfMass n p k ω ^ 2) μ :=
      ((memLp_two_sqCenterOfMass_sandpileConfig hp0.le hp1 n k).sub hsum).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (integral_hatSqCenterOfMass_sq_le hp0 hp1 n k)
  have hae : ∀ᵐ ω ∂μ, g ω ≤ liminf (fun k ↦ f k ω) atTop := by
    filter_upwards [ae_lt_top_stabTime hp0 hp1 n] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    have hconst : Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω)) :=
      tendsto_atTop_of_eventually_const (i₀ := m) fun k hk ↦ by
        have hle : stabTime n ω ≤ k := hm ▸ Nat.cast_le.mpr hk
        dsimp only [f, g]; rw [hatSqCenterOfMass_def, sandpileConfig_of_stabTime_le hle,
          sum_range_indicator_lt_stabTime_eq_toReal_of_le hle]
    rw [hconst.liminf_eq]
  exact (lintegral_mono_ae hae).trans ((lintegral_liminf_le hf_meas).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently))

/-- `(sqCenterOfMass (finalConfig n ω) - 2 * p * (stabTime n ω : ℝ≥0∞).toReal)^2` is integrable
for `0 < p ≤ 1`. -/
theorem integrable_hatSqCenterOfMass_final_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    Integrable (fun ω ↦ (sqCenterOfMass (finalConfig n ω) -
        2 * p * (stabTime n ω : ℝ≥0∞).toReal) ^ 2) (sandpileMeasure p hp0.le hp1) := by
  have hm : Measurable (fun ω ↦ (sqCenterOfMass (finalConfig n ω) -
      2 * p * (stabTime n ω : ℝ≥0∞).toReal) ^ 2) := ((measurable_sqCenterOfMass_finalConfig n).sub
    (((measurable_of_countable_domain fun m : ℕ∞ ↦ (m : ℝ≥0∞)).comp
      (measurable_stabTime n)).ennreal_toReal.const_mul (2 * p))).pow_const 2
  refine ⟨hm.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
  have heq : (∫⁻ ω, ‖(sqCenterOfMass (finalConfig n ω) -
      2 * p * (stabTime n ω : ℝ≥0∞).toReal) ^ 2‖ₑ ∂sandpileMeasure p hp0.le hp1) =
      ∫⁻ ω, ENNReal.ofReal ((sqCenterOfMass (finalConfig n ω) -
        2 * p * (stabTime n ω : ℝ≥0∞).toReal) ^ 2) ∂sandpileMeasure p hp0.le hp1 :=
    lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
  rw [heq]; exact (lintegral_hatSqCenterOfMass_final_sq_le hp0 hp1 n).trans_lt ENNReal.ofReal_lt_top

/-- Second-moment bound for the final compensated square center of mass:
`∫ ω, (S_{K_n}^{(n)} - 2p K_n)^2 ∂P ≤ (2n + 3)^2 * n^3 / (2p)` for `0 < p ≤ 1`. -/
theorem integral_hatSqCenterOfMass_final_sq_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∫ ω, (sqCenterOfMass (finalConfig n ω) - 2 * p * (stabTime n ω : ℝ≥0∞).toReal) ^ 2
        ∂sandpileMeasure p hp0.le hp1 ≤ (2 * (n : ℝ) + 3) ^ 2 * (n : ℝ) ^ 3 / (2 * p) := by
  have h := lintegral_hatSqCenterOfMass_final_sq_le hp0 hp1 n
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_hatSqCenterOfMass_final_sq hp0 hp1 n)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)] at h
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at hto

end Papers.arxiv_2605_10361

end
