module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2601_01447.ReserveModel
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic
public import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime
public import TauCeti.Probability.Process.Filtration.NullAugmentation
public import TauCeti.Probability.Renewal.Exponential.Basic

import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.Process.HittingTime

/-!
# Ruin Time, Jump Times, Measurability, and Survival Probabilities

Formalization of the jump arrival times, ruin stopping time $\tau^u$, null-measurability of ruin
events, finite-horizon and infinite-horizon survival and ruin probabilities $\Phi(u)$ and
$\Psi(u) = 1 - \Phi(u)$, monotonicity properties, and the zero-capital boundary limit
$\Phi(0+) = \Phi(0) = 0$ (Section 3, Lemma 3) for Platon Promyslov's *"On the
integro-differential equation arising in the ruin problem for annuity payment models"*
(`arXiv:2601.01447`).

## Main declarations

* `Papers.arxiv_2601_01447.jumpTime`, `Papers.arxiv_2601_01447.ruinTime`,
  `Papers.arxiv_2601_01447.survivalProb`, `Papers.arxiv_2601_01447.ruinProb`,
  `Papers.arxiv_2601_01447.infSurvivalProb`, `Papers.arxiv_2601_01447.infRuinProb`,
  `Papers.arxiv_2601_01447.hasLaw_jumpTime`,
  `Papers.arxiv_2601_01447.min_ruinTime_jumpTime_zero_eq`,
  `Papers.arxiv_2601_01447.nullMeasurableSet_ruinTime_le`,
  `Papers.arxiv_2601_01447.isStoppingTime_ruinTime_nullAugment`,
  `Papers.arxiv_2601_01447.survivalProb_add_ruinProb`,
  `Papers.arxiv_2601_01447.infSurvivalProb_add_infRuinProb`,
  `Papers.arxiv_2601_01447.tendsto_infSurvivalProb_nhdsGT`.

## Source correspondence

* Section 1 (line 119): `ruinTime`, `survivalProb`, `ruinProb`, `infSurvivalProb`, `infRuinProb`.
* Section 3 (Lemma 3, lines 337–359): `min_ruinTime_jumpTime_zero_eq`,
  `tendsto_infSurvivalProb_nhdsGT`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01447
/-! ### 3. Jump Times, Ruin Time, and Ruin/Survival Probabilities -/

section RuinAndSurvival
variable {Ω : Type*}

/-- The `n`-th jump arrival time (0-indexed) of `jumpMeasure`. -/
def jumpTime (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ((jumpMeasure ω).map Prod.fst).occurrenceTime n

theorem jumpTime_def (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (n : ℕ) :
    jumpTime jumpMeasure n = fun ω ↦ ((jumpMeasure ω).map Prod.fst).occurrenceTime n := rfl

@[simp, grind =]
theorem jumpTime_apply (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (n : ℕ) (ω : Ω) :
    jumpTime jumpMeasure n ω = ((jumpMeasure ω).map Prod.fst).occurrenceTime n := rfl

theorem monotone_jumpTime (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (ω : Ω) :
    Monotone (fun n ↦ jumpTime jumpMeasure n ω) :=
  ((jumpMeasure ω).map Prod.fst).monotone_occurrenceTime

@[fun_prop]
theorem measurable_jumpTime [MeasurableSpace Ω] {jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)}
    (hJ : Measurable jumpMeasure) (n : ℕ) : Measurable (jumpTime jumpMeasure n) :=
  (Measure.measurable_occurrenceTime n).comp
    ((Measure.measurable_map Prod.fst measurable_fst).comp hJ)

private lemma isPoissonRandomMeasure_map_fst [MeasurableSpace Ω] {p : AnnuityParams}
    {ν : Measure ℝ} {m : ReserveModel Ω} (hp : IsValidAnnuityParams p)
    (hν : IsValidJumpMeasure ν) (hm : IsValidReserveModel p ν m) :
    IsPoissonRandomMeasure m.P (fun ω ↦ (m.jumpMeasure ω).map Prod.fst)
      ((p.lam.toNNReal : ℝ≥0∞) • nnvolume) := by
  have := hν.isProbabilityMeasure
  have hcoe : ENNReal.ofReal p.lam = (p.lam.toNNReal : ℝ≥0∞) := by
    conv_lhs => rw [← Real.coe_toNNReal p.lam hp.lam_pos.le]
    exact ENNReal.ofReal_coe_nnreal
  have hmap : ((ENNReal.ofReal p.lam • nnvolume).prod ν).map Prod.fst =
      (p.lam.toNNReal : ℝ≥0∞) • nnvolume := by
    rw [Measure.map_fst_prod, measure_univ, one_smul, hcoe]
  exact hmap ▸ (hm.isPoissonRandomMeasure).map measurable_fst

theorem hasLaw_jumpTime [MeasurableSpace Ω] {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hp : IsValidAnnuityParams p) (hν : IsValidJumpMeasure ν)
    (hm : IsValidReserveModel p ν m) (n : ℕ) :
    HasLaw (jumpTime m.jumpMeasure n) ((gammaMeasure (n + 1) p.lam).map ENNReal.ofReal) m.P := by
  simpa only [jumpTime_def, Real.coe_toNNReal p.lam hp.lam_pos.le] using
    (isPoissonRandomMeasure_map_fst hp hν hm).hasLaw_occurrenceTime
      (Real.toNNReal_pos.mpr hp.lam_pos) n

theorem hasLaw_toReal_jumpTime [MeasurableSpace Ω] {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hp : IsValidAnnuityParams p) (hν : IsValidJumpMeasure ν)
    (hm : IsValidReserveModel p ν m) (n : ℕ) :
    HasLaw (fun ω ↦ (jumpTime m.jumpMeasure n ω).toReal) (gammaMeasure (n + 1) p.lam) m.P := by
  simpa only [jumpTime_def, Real.coe_toNNReal p.lam hp.lam_pos.le] using
    (isPoissonRandomMeasure_map_fst hp hν hm).hasLaw_toReal_occurrenceTime
      (Real.toNNReal_pos.mpr hp.lam_pos) n

theorem hasLaw_toReal_jumpTime_zero [MeasurableSpace Ω] {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hp : IsValidAnnuityParams p) (hν : IsValidJumpMeasure ν)
    (hm : IsValidReserveModel p ν m) :
    HasLaw (fun ω ↦ (jumpTime m.jumpMeasure 0 ω).toReal) (expMeasure p.lam) m.P := by
  simpa only [Nat.cast_zero, zero_add, expMeasure] using hasLaw_toReal_jumpTime hp hν hm 0

theorem ae_forall_jumpTime_pos_lt_top [MeasurableSpace Ω] {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hp : IsValidAnnuityParams p) (hν : IsValidJumpMeasure ν)
    (hm : IsValidReserveModel p ν m) :
    ∀ᵐ ω ∂m.P, ∀ n, 0 < jumpTime m.jumpMeasure n ω ∧ jumpTime m.jumpMeasure n ω < ∞ := by
  simpa only [jumpTime_def] using
    (isPoissonRandomMeasure_map_fst hp hν hm).ae_forall_occurrenceTime_pos_lt_top
      (Real.toNNReal_pos.mpr hp.lam_pos)

/-- First entrance time into `(-∞, 0]` of the capital reserve process `reserveProcess`. -/
def ruinTime (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) (ω : Ω) : ℝ≥0∞ :=
  hittingAfter (reserveProcess p W jumpMeasure u) (Iic 0) 0 ω

theorem ruinTime_def (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) :
    ruinTime p W jumpMeasure u =
      fun ω ↦ hittingAfter (reserveProcess p W jumpMeasure u) (Iic 0) 0 ω := rfl

@[simp, grind =]
theorem ruinTime_apply (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) (u : ℝ) (ω : Ω) :
    ruinTime p W jumpMeasure u ω =
      hittingAfter (reserveProcess p W jumpMeasure u) (Iic 0) 0 ω := rfl

theorem ruinTime_eq_zero_of_nonpos {p : AnnuityParams} {W : ℝ≥0 → Ω → ℝ}
    {jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)} {u : ℝ} {ω : Ω} (hu : u ≤ 0) (h0 : W 0 ω = 0) :
    ruinTime p W jumpMeasure u ω = 0 := by
  have hmem : reserveProcess p W jumpMeasure u 0 ω ∈ Iic (0 : ℝ) := by
    rw [reserveProcess_zero p W jumpMeasure u h0]; exact hu
  exact le_antisymm (hittingAfter_le_of_mem bot_le hmem) bot_le

theorem ruinTime_mono_initial (p : AnnuityParams) (W : ℝ≥0 → Ω → ℝ)
    (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (ω : Ω) :
    ruinTime p W jumpMeasure u₁ ω ≤ ruinTime p W jumpMeasure u₂ ω := by
  classical
  simp only [ruinTime_apply, hittingAfter_def]
  split_ifs with h1 h2 h2
  · exact WithTop.coe_le_coe.mpr (csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ h2 fun s ⟨hs0, hs2⟩ ↦
      ⟨hs0, (reserveProcess_mono_initial p W jumpMeasure hu s ω).trans hs2⟩)
  · exact le_top
  · obtain ⟨s, hs0, hs2⟩ := h2
    exact absurd ⟨s, hs0, (reserveProcess_mono_initial p W jumpMeasure hu s ω).trans hs2⟩ h1
  · exact le_rfl

theorem min_ruinTime_jumpTime_zero_eq {p : AnnuityParams} {W : ℝ≥0 → Ω → ℝ}
    {jumpMeasure : Ω → Measure (ℝ≥0 × ℝ)} {u : ℝ} {ω : Ω}
    (hcont : Continuous (fun s ↦ W s ω)) (hint : (jumpMeasure ω).IsIntegerValued)
    (hnonneg : jumpMeasure ω ((univ : Set ℝ≥0) ×ˢ Iio 0) = 0) :
    min (ruinTime p W jumpMeasure u ω) (jumpTime jumpMeasure 0 ω) =
      min (hittingAfter (reserveHat p W u) (Iic 0) 0 ω) (jumpTime jumpMeasure 0 ω) := by
  classical
  let τ : WithTop ℝ≥0 := ruinTime p W jumpMeasure u ω
  let τhat : WithTop ℝ≥0 := hittingAfter (reserveHat p W u) (Iic 0) 0 ω
  let T₁ : WithTop ℝ≥0 := jumpTime jumpMeasure 0 ω
  have hge_hat : ∀ s : ℝ≥0, reserveHat p W u s ω ≤ reserveProcess p W jumpMeasure u s ω := by
    intro s; rw [reserveProcess_eq_reserveHat_add]
    refine le_add_of_nonneg_right (mul_nonneg (discountBase_nonneg p W s ω)
      (integral_nonneg_of_ae (ae_restrict_of_ae ?_)))
    have hae : ∀ᵐ q : ℝ≥0 × ℝ ∂(jumpMeasure ω), 0 ≤ q.2 := by
      rw [ae_iff, show {q : ℝ≥0 × ℝ | ¬ 0 ≤ q.2} = (univ : Set ℝ≥0) ×ˢ Iio (0 : ℝ) by ext q; simp]
      exact hnonneg
    exact hae.mono fun q hq ↦ mul_nonneg (inv_nonneg.mpr (discountBase_nonneg p W q.1 ω)) hq
  have hτ_le : τhat ≤ τ := by
    simp only [τ, τhat, ruinTime_apply, hittingAfter_def]
    split_ifs with h1 h2 h2
    · exact WithTop.coe_le_coe.mpr (csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ h2 fun s ⟨hs0, hs2⟩ ↦
        ⟨hs0, (hge_hat s).trans hs2⟩)
    · exact le_top
    · obtain ⟨s, hs0, hs2⟩ := h2
      exact absurd ⟨s, hs0, (hge_hat s).trans hs2⟩ h1
    · exact le_rfl
  refine le_antisymm ?_ (min_le_min_right T₁ hτ_le)
  rcases lt_or_ge τhat T₁ with hτT | hT
  · obtain ⟨u₀, hu₀_eq, -, hu₀_mem⟩ :=
      isClosed_Iic.exists_hittingAfter_eq (continuous_reserveHat p u hcont)
        (ne_top_of_lt (hτT.trans_le le_top))
    have hu₀_lt : (u₀ : WithTop ℝ≥0) < T₁ := by rw [← hu₀_eq]; exact hτT
    have hfst_zero : ((jumpMeasure ω).map Prod.fst) (Iic u₀) = 0 := by
      by_contra hne
      exact hu₀_lt.not_ge (((jumpMeasure ω).map Prod.fst).occurrenceTime_le_of_le
        (by simpa using (hint.map (f := Prod.fst)).one_le_apply hne))
    have hIoc_zero : jumpMeasure ω (Ioc 0 u₀ ×ˢ (univ : Set ℝ)) = 0 :=
      measure_mono_null (prod_mono Ioc_subset_Iic_self Subset.rfl) (by
        rwa [Measure.map_apply measurable_fst measurableSet_Iic,
          show Prod.fst ⁻¹' Iic u₀ = Iic u₀ ×ˢ (univ : Set ℝ) by ext q; simp] at hfst_zero)
    have hX_mem : reserveProcess p W jumpMeasure u u₀ ω ∈ Iic (0 : ℝ) := by
      rw [reserveProcess_eq_reserveHat_of_no_jump_zero p W jumpMeasure u hIoc_zero]; exact hu₀_mem
    exact le_min ((min_le_left τ T₁).trans
      ((hittingAfter_le_of_mem bot_le hX_mem).trans hu₀_eq.symm.le)) (min_le_right τ T₁)
  · exact (min_le_right τ T₁).trans_eq (min_eq_right hT).symm

/-! #### Measurability Helpers for Ruin Events -/

section MeasurabilityHelpers

private structure SubΩ {Ω : Type*} (m₀ : MeasurableSpace Ω) (P : Ω → Prop) where
  val : Ω
  prop : P val

private instance instMeasurableSpaceSubΩ {Ω : Type*} (m₀ : MeasurableSpace Ω)
    (P : Ω → Prop) : MeasurableSpace (SubΩ m₀ P) :=
  MeasurableSpace.comap SubΩ.val m₀

private lemma measurable_caratheodory_nnreal {α : Type*} [MeasurableSpace α]
    {f : ℝ≥0 → α → ℝ} (hf_cont : ∀ a, Continuous (fun r ↦ f r a))
    (hf_meas : ∀ r, Measurable (f r)) :
    Measurable (fun p : ℝ≥0 × α ↦ f p.1 p.2) := by
  let approx : ℕ → ℝ≥0 × α → ℝ := fun k p ↦ f ((⌊(p.1 : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k) p.2
  have happrox_meas : ∀ k, Measurable (approx k) := fun k ↦ by
    let g : ℕ × α → ℝ := fun q ↦ f ((q.1 : ℝ≥0) / 2 ^ k) q.2
    have hg : Measurable g := fun S hS ↦ by
      rw [show g ⁻¹' S = ⋃ m : ℕ, {m} ×ˢ (f ((m : ℝ≥0) / 2 ^ k) ⁻¹' S) by ext ⟨m, a⟩; simp [g]]
      exact MeasurableSet.iUnion fun m ↦ (measurableSet_singleton m).prod (hf_meas _ hS)
    exact hg.comp (((NNReal.continuous_coe.measurable.mul measurable_const).nat_floor.comp
      measurable_fst).prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  refine ((hf_cont p.2).tendsto p.1).comp (NNReal.tendsto_coe.mp ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
    tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · have hpos : (0 : ℝ) < 2 ^ k := by positivity
    have hlt := Nat.lt_floor_add_one ((p.1 : ℝ) * 2 ^ k)
    push_cast; rw [le_div_iff₀ hpos, sub_mul]
    have h1 : (2 ^ k : ℝ)⁻¹ * 2 ^ k = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  · have hpos : (0 : ℝ) < 2 ^ k := by positivity
    push_cast; rw [div_le_iff₀ hpos]; exact Nat.floor_le (by positivity)

private lemma measurable_option_elim_prod {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    [Nonempty X] {e : α → Option X} (he : Measurable e) {h : X × α → ℝ} (hh : Measurable h) :
    Measurable (fun a ↦ (e a).elim (0 : ℝ) (fun x ↦ h (x, a))) := by
  let H : Option X × α → ℝ := fun p ↦
    if p.1.elim false (fun _ ↦ true) = true then h (p.1.elim (Classical.arbitrary X) id, p.2) else 0
  have hH : Measurable H := Measurable.ite
    ((measurableSet_singleton true).preimage
      ((Option.measurable_elim false measurable_const).comp measurable_fst))
    (hh.comp (((Option.measurable_elim (Classical.arbitrary X) measurable_id).comp
      measurable_fst).prodMk measurable_snd))
    measurable_const
  rw [show (fun a ↦ (e a).elim (0 : ℝ) (fun x ↦ h (x, a))) = H ∘ (fun a ↦ (e a, a)) by
    ext a; cases hea : e a <;> simp [H, hea]]
  exact hH.comp (he.prodMk measurable_id)

private lemma measurable_finset_range_sum {α : Type*} [MeasurableSpace α]
    {K : α → ℕ} (hK : Measurable K) {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun a ↦ ∑ n ∈ Finset.range (K a), f n a) := by
  let S : ℕ × α → ℝ := fun q ↦ ∑ n ∈ Finset.range q.1, f n q.2
  have hS : Measurable S := fun U hU ↦ by
    rw [show S ⁻¹' U = ⋃ m : ℕ, {m} ×ˢ ((fun a ↦ ∑ n ∈ Finset.range m, f n a) ⁻¹' U) by
      ext ⟨m, a⟩; simp [S]]
    exact MeasurableSet.iUnion fun m ↦
      (measurableSet_singleton m).prod ((Finset.measurable_sum _ fun n _ ↦ hf n) hU)
  exact hS.comp (hK.prodMk measurable_id)

private lemma integral_finset_range_option_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (e : ℕ → Option X) (s : Finset ℕ) (f : X → ℝ) :
    Integrable f (∑ n ∈ s, (e n).elim 0 Measure.dirac) ∧
      ∫ x, f x ∂(∑ n ∈ s, (e n).elim 0 Measure.dirac) = ∑ n ∈ s, (e n).elim 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have hterm : Integrable f ((e k).elim 0 Measure.dirac) ∧
        ∫ x, f x ∂((e k).elim 0 Measure.dirac) = (e k).elim 0 f := by
      cases e k with
      | none => exact ⟨integrable_zero_measure, by simp⟩
      | some x =>
        dsimp only [Option.elim_some]
        refine ⟨⟨aestronglyMeasurable_const.congr (ae_eq_dirac f).symm, ?_⟩, integral_dirac f x⟩
        rw [hasFiniteIntegral_iff_norm, lintegral_dirac]; exact ENNReal.coe_lt_top
    exact ⟨hterm.1.add_measure ih.1, by rw [integral_add_measure hterm.1 ih.1, hterm.2, ih.2]⟩

private lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) {S : Set X} (_hS : MeasurableSet S) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma measure_eq_finset_range_sum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : ℕ → Option X) (k : ℕ) (hk : μ univ = (k : ℝ≥0∞))
    (henone : ∀ n, e n = none ↔ μ univ ≤ n)
    (hesum : μ = Measure.sum (fun n ↦ (e n).elim 0 Measure.dirac)) :
    μ = ∑ n ∈ Finset.range k, (e n).elim 0 Measure.dirac := by
  rw [hesum]; ext S hS
  rw [Measure.sum_apply _ hS, measure_finset_sum_apply _ _ hS, tsum_eq_sum (s := Finset.range k)]
  intro n hn
  simp [(henone n).mpr (by rw [hk]; exact_mod_cast Nat.le_of_not_lt (Finset.mem_range.not.mp hn))]

private lemma prod_measure_Iic_lt_top (lam : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (T : ℝ≥0) :
    ((ENNReal.ofReal lam • nnvolume).prod ν) (Iic T ×ˢ (univ : Set ℝ)) < ∞ := by
  rw [Measure.prod_apply (measurableSet_Iic.prod MeasurableSet.univ)]
  simp_rw [show ∀ x : ℝ≥0, ν (Prod.mk x ⁻¹' (Iic T ×ˢ (univ : Set ℝ))) =
      (Iic T).indicator (fun _ ↦ ν univ) x from fun x ↦ by by_cases hx : x ≤ T <;> simp [hx]]
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_const, smul_apply, smul_eq_mul,
    nnvolume_Iic]
  exact ENNReal.mul_lt_top (measure_lt_top ν univ)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)

private lemma continuousWithinAt_reserveProcess_of_no_jump
    (p : AnnuityParams) {W : ℝ≥0 → Ω → ℝ} (jumpMeasure : Ω → Measure (ℝ≥0 × ℝ))
    (u : ℝ) {ω : Ω} (hW : Continuous (fun s ↦ W s ω))
    {u₀ b₀ r : ℝ≥0} {s_set : Set ℝ≥0} (hur : u₀ ≤ r) (hrb : r < b₀)
    (hno : jumpMeasure ω (Ioc u₀ b₀ ×ˢ (univ : Set ℝ)) = 0)
    (hev : ∀ᶠ s in 𝓝[s_set] r, u₀ ≤ s) :
    ContinuousWithinAt (fun s ↦ reserveProcess p W jumpMeasure u s ω) s_set r := by
  let f : ℝ≥0 → ℝ := fun s ↦ reserveProcess p W jumpMeasure u s ω
  let J : ℝ≥0 → ℝ := fun s ↦
    ∫ q in (Ioc 0 s ×ˢ (univ : Set ℝ)), (discountBase p W q.1 ω)⁻¹ * q.2 ∂(jumpMeasure ω)
  let g : ℝ≥0 → ℝ := fun s ↦ reserveHat p W u s ω + discountBase p W s ω * J u₀
  have hg_cont : Continuous g :=
    (continuous_reserveHat p u hW).add ((continuous_discountBase p hW).mul continuous_const)
  have hfg_eq : f =ᶠ[𝓝[s_set] r] g := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hrb), hev]
      with s (hsb : s < b₀) (hus : u₀ ≤ s)
    dsimp only [f, g, J]
    rw [reserveProcess_eq_reserveHat_add p W jumpMeasure u s ω,
      jumpIntegral_eq_of_no_jump p W jumpMeasure hus ω
        (measure_mono_null (prod_mono (Ioc_subset_Ioc_right hsb.le) Subset.rfl) hno)]
  have hgr : f r = g r := by
    dsimp only [f, g, J]
    rw [reserveProcess_eq_reserveHat_add p W jumpMeasure u r ω,
      jumpIntegral_eq_of_no_jump p W jumpMeasure hur ω
        (measure_mono_null (prod_mono (Ioc_subset_Ioc_right hrb.le) Subset.rfl) hno)]
  exact hg_cont.continuousWithinAt.congr_of_eventuallyEq hfg_eq hgr

private lemma hittingAfter_le_iff_of_rightContinuous_of_finite_jumps
    {t : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hrc : ∀ r ∈ Icc 0 t, ContinuousWithinAt f (Ici r) r)
    {K : ℕ} (τ : Fin K → ℝ≥0)
    (hcont_off : ∀ r ∈ Icc 0 t, (∀ i : Fin K, τ i ≠ r) → ContinuousWithinAt f (Icc 0 t) r) :
    hittingAfter (fun r (_ : Unit) ↦ f r) (Iic 0) 0 () ≤ t ↔
      (f 0 ≤ 0 ∨ f t ≤ 0 ∨ (∃ i : Fin K, τ i ≤ t ∧ f (τ i) ≤ 0) ∨
        ∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ q₁ < q₂ ∧ (q₂ : ℝ) ≤ t ∧
          (∀ i : Fin K, ¬ ((q₁ : ℝ) ≤ τ i ∧ (τ i : ℝ) ≤ q₂)) ∧
          ∀ k : ℕ, ∃ q : ℚ, q₁ ≤ q ∧ q ≤ q₂ ∧ f (q : ℝ).toNNReal < 1 / ((k : ℝ) + 1)) := by
  classical
  let F : Finset ℝ≥0 := Finset.univ.image τ
  constructor
  · intro hhit
    have hex_le : ∃ r ∈ Icc 0 t, f r ≤ 0 := by
      by_contra hno; push Not at hno
      have hex_j : ∃ j : ℝ≥0, 0 ≤ j ∧ f j ∈ Iic (0 : ℝ) := by
        by_contra hj
        rw [show hittingAfter (fun r (_ : Unit) ↦ f r) (Iic 0) 0 () = ⊤ by
          simp only [hittingAfter_def, ite_eq_right_iff]; exact fun h ↦ absurd h hj] at hhit
        exact (WithTop.coe_lt_top t).not_ge hhit
      let u : ℝ≥0 := sInf {i : ℝ≥0 | 0 ≤ i ∧ f i ≤ 0}
      have hu_le : u ≤ t := by
        simp only [hittingAfter_def, ite_eq_left hex_j] at hhit; exact WithTop.coe_le_coe.mp hhit
      obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hrc u ⟨zero_le, hu_le⟩).eventually (Ioi_mem_nhds (hno u ⟨zero_le, hu_le⟩)))
      have hδ2_pos : (0 : ℝ) < δ / 2 := half_pos (show (0 : ℝ) < δ from hδ_pos)
      refine (lt_add_of_pos_right u (Real.toNNReal_pos.mpr hδ2_pos)).not_ge
        (le_csInf hex_j fun i hi ↦ ?_)
      by_contra hlt; push Not at hlt
      rcases lt_or_ge i u with hiu | hui
      · exact hiu.not_ge (csInf_le ⟨0, fun _ h ↦ h.1⟩ hi)
      · have hdist : dist i u < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hui))]
          have h1 : (i : ℝ) < (u : ℝ) + ↑(δ / 2).toNNReal := NNReal.coe_lt_coe.mpr hlt
          rw [Real.coe_toNNReal _ hδ2_pos.le] at h1; linarith
        exact (hδ_mem ⟨hdist, hui⟩).not_ge hi.2
    obtain ⟨r, hr, hfr⟩ := hex_le
    by_cases hr0 : r = 0
    · exact Or.inl (hr0 ▸ hfr)
    · by_cases hrt : r = t
      · exact Or.inr (Or.inl (hrt ▸ hfr))
      · by_cases hrF : r ∈ F
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hrF
          exact Or.inr (Or.inr (Or.inl ⟨i, hr.2, hfr⟩))
        · refine Or.inr (Or.inr (Or.inr ?_))
          let S : Finset ℝ≥0 := insert 0 (insert t F)
          let S_lt : Finset ℝ≥0 := S.filter (· < r)
          have hS_lt_ne : S_lt.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 _, pos_iff_ne_zero.mpr hr0⟩⟩
          let a : ℝ≥0 := S_lt.max' hS_lt_ne
          have ha_lt : (a : ℝ) < (r : ℝ) :=
            NNReal.coe_lt_coe.mpr (Finset.mem_filter.mp (S_lt.max'_mem hS_lt_ne)).2
          let S_gt : Finset ℝ≥0 := S.filter (r < ·)
          have hrt_lt : r < t := lt_of_le_of_ne hr.2 hrt
          have hS_gt_ne : S_gt.Nonempty := ⟨t, Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self t F), hrt_lt⟩⟩
          let b : ℝ≥0 := S_gt.min' hS_gt_ne
          have hb_gt : (r : ℝ) < (b : ℝ) :=
            NNReal.coe_lt_coe.mpr (Finset.mem_filter.mp (S_gt.min'_mem hS_gt_ne)).2
          obtain ⟨q₁, haq₁, hq₁r⟩ := exists_rat_btwn ha_lt
          obtain ⟨q₂, hrq₂, hq₂b⟩ := exists_rat_btwn hb_gt
          have hq₁_nonneg : 0 ≤ q₁ := by exact_mod_cast a.coe_nonneg.trans haq₁.le
          have hq₂_le_t : (q₂ : ℝ) ≤ t := hq₂b.le.trans (NNReal.coe_le_coe.mpr
            (Finset.min'_le S_gt t (Finset.mem_filter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self t F), hrt_lt⟩)))
          refine ⟨q₁, q₂, hq₁_nonneg, Rat.cast_lt.mp (hq₁r.trans hrq₂), hq₂_le_t, ?_, ?_⟩
          · intro i ⟨hqs1, hqs2⟩
            have hiS : τ i ∈ S := Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ (Finset.mem_univ i)))
            rcases lt_trichotomy (τ i) r with hsr | hsr | hrs
            · linarith [NNReal.coe_le_coe.mpr
                (Finset.le_max' S_lt (τ i) (Finset.mem_filter.mpr ⟨hiS, hsr⟩))]
            · exact hrF (hsr ▸ Finset.mem_image_of_mem τ (Finset.mem_univ i))
            · linarith [NNReal.coe_le_coe.mpr
                (Finset.min'_le S_gt (τ i) (Finset.mem_filter.mpr ⟨hiS, hrs⟩))]
          · intro k
            have hτ_ne : ∀ i : Fin K, τ i ≠ r :=
              fun i hi ↦ hrF (hi ▸ Finset.mem_image_of_mem τ (Finset.mem_univ i))
            obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp
              ((hcont_off r hr hτ_ne).eventually
                (Iio_mem_nhds (hfr.trans_lt (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))))
            have hlo_lt_hi :
                max (q₁ : ℝ) ((r : ℝ) - δ / 2) < min (q₂ : ℝ) ((r : ℝ) + δ / 2) := by
              simp only [lt_min_iff, max_lt_iff]
              refine ⟨⟨hq₁r.trans hrq₂, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
            obtain ⟨(q : ℚ), hloq, hqhi⟩ := exists_rat_btwn hlo_lt_hi
            have hq_ge1 : q₁ ≤ q := Rat.cast_le.mp ((le_max_left _ _).trans hloq.le)
            have hq_le2 : q ≤ q₂ := Rat.cast_le.mp (hqhi.le.trans (min_le_left _ _))
            have hq_coe : ((q : ℝ).toNNReal : ℝ) = q :=
              Real.coe_toNNReal _ ((Rat.cast_nonneg.mpr hq₁_nonneg).trans (Rat.cast_le.mpr hq_ge1))
            have hq_mem : (q : ℝ).toNNReal ∈ Icc 0 t := ⟨zero_le, NNReal.coe_le_coe.mp
              (by rw [hq_coe]; exact (Rat.cast_le.mpr hq_le2).trans hq₂_le_t)⟩
            have hq_dist : (q : ℝ).toNNReal ∈ Metric.ball r δ := by
              rw [Metric.mem_ball, NNReal.dist_eq, hq_coe, abs_lt]
              have h1 : (r : ℝ) - δ / 2 < q := (le_max_right _ _).trans_lt hloq
              have h2 : (q : ℝ) < (r : ℝ) + δ / 2 := hqhi.trans_le (min_le_right _ _)
              constructor <;> linarith
            exact ⟨q, hq_ge1, hq_le2, hδ_mem ⟨hq_dist, hq_mem⟩⟩
  · rintro (hf0 | hft | ⟨i, hit, hfi⟩ | ⟨q₁, q₂, hq₁0, hq₁₂, hq₂t, hFdisj, happrox⟩)
    · exact (hittingAfter_le_of_mem bot_le (show f 0 ∈ Iic 0 from hf0)).trans bot_le
    · exact hittingAfter_le_of_mem bot_le (show f t ∈ Iic 0 from hft)
    · exact (hittingAfter_le_of_mem bot_le (show f (τ i) ∈ Iic 0 from hfi)).trans
        (WithTop.coe_le_coe.mpr hit)
    · let u : ℝ≥0 := (q₁ : ℝ).toNNReal; let v : ℝ≥0 := (q₂ : ℝ).toNNReal
      have hu_coe : (u : ℝ) = q₁ := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq₁0)
      have hv_coe : (v : ℝ) = q₂ :=
        Real.coe_toNNReal _ ((Rat.cast_nonneg.mpr hq₁0).trans (Rat.cast_le.mpr hq₁₂.le))
      have huv : u ≤ v :=
        NNReal.coe_le_coe.mp (by rw [hu_coe, hv_coe]; exact Rat.cast_le.mpr hq₁₂.le)
      have hsub_t : Icc u v ⊆ Icc 0 t :=
        fun _ hs ↦ ⟨zero_le, hs.2.trans (NNReal.coe_le_coe.mp (by rw [hv_coe]; exact hq₂t))⟩
      obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨u, left_mem_Icc.mpr huv⟩
        (fun s hs ↦ (hcont_off s (hsub_t hs) fun i hi ↦ hFdisj i
          ⟨hu_coe ▸ hi ▸ NNReal.coe_le_coe.mpr hs.1,
           hv_coe ▸ hi ▸ NNReal.coe_le_coe.mpr hs.2⟩).mono hsub_t)
      have hr₀_le : f r₀ ≤ 0 := by
        refine le_of_tendsto_of_tendsto' tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun k ↦ ?_
        obtain ⟨q, hq1, hq2, hfq⟩ := happrox k
        have hq_coe : ((q : ℝ).toNNReal : ℝ) = q :=
          Real.coe_toNNReal _ ((Rat.cast_nonneg.mpr hq₁0).trans (Rat.cast_le.mpr hq1))
        exact (hr₀_min ⟨NNReal.coe_le_coe.mp (by rw [hu_coe, hq_coe]; exact Rat.cast_le.mpr hq1),
          NNReal.coe_le_coe.mp (by rw [hv_coe, hq_coe]; exact Rat.cast_le.mpr hq2)⟩).trans hfq.le
      exact (hittingAfter_le_of_mem bot_le (show f r₀ ∈ Iic 0 from hr₀_le)).trans
        (WithTop.coe_le_coe.mpr (hsub_t hr₀_mem).2)

end MeasurabilityHelpers

/-- For a valid reserve model with finite jump-size measure, `{ω | ruinTime ... ≤ t}` agrees
`m.P`-almost everywhere with an `m.ℱ t`-measurable event. -/
private theorem exists_measurableSet_ae_eq_ruinTime_le [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} [IsFiniteMeasure ν] {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) (t : ℝ≥0) :
    ∃ U : Set Ω, MeasurableSet[m.ℱ t] U ∧
      {ω | ruinTime p m.W m.jumpMeasure u ω ≤ t} =ᵐ[m.P] U := by
  classical
  let μt : Ω → Measure (ℝ≥0 × ℝ) := fun ω ↦ (m.jumpMeasure ω).restrict (Iic t ×ˢ (univ : Set ℝ))
  let P_sub : Ω → Prop := fun ω ↦ IsFiniteMeasure (μt ω) ∧ (μt ω).IsIntegerValued
  let α : Type _ := SubΩ (m.ℱ t) P_sub
  let mα : MeasurableSpace α := instMeasurableSpaceSubΩ (m.ℱ t) P_sub
  have hval_meas : @Measurable α Ω mα (m.ℱ t) SubΩ.val := comap_measurable SubΩ.val
  have hμ_sub : Measurable (fun a : α ↦ μt a.val) := (hm.adapted_jumpMeasure t).comp hval_meas
  obtain ⟨e, he_meas, he_none, he_sum⟩ :=
    hμ_sub.exists_finite_occurrence_enumeration (fun a ↦ a.prop.1) (fun a ↦ a.prop.2)
  let K : α → ℕ := fun a ↦ ⌊(μt a.val univ).toReal⌋₊
  have hK_meas : Measurable K :=
    (ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe MeasurableSet.univ).comp hμ_sub)).nat_floor
  have hK_eq : ∀ a : α, μt a.val univ = (K a : ℝ≥0∞) := fun a ↦ by
    have := a.prop.1
    obtain ⟨k, hk⟩ := a.prop.2.exists_eq_natCast MeasurableSet.univ (measure_lt_top _ _)
    simp [K, hk]
  have hμ_fin_sum : ∀ a : α, μt a.val = ∑ n ∈ Finset.range (K a), (e a n).elim 0 Measure.dirac :=
    fun a ↦ measure_eq_finset_range_sum (μt a.val) (e a) (K a) (hK_eq a) (he_none a) (he_sum a)
  let Z := discountBase p m.W
  have hZ_trunc : Measurable (fun q : ℝ≥0 × α ↦ Z (min q.1 t) q.2.val) :=
    measurable_caratheodory_nnreal (f := fun r (a : α) ↦ Z (min r t) a.val)
      (fun a ↦ (continuous_discountBase p (hm.continuous_W a.val)).comp
        (continuous_id.min continuous_const))
      fun r ↦ ((adapted_discountBase p hm.isFilteredPreBrownian.adapted (min r t)).mono
        (m.ℱ.mono (min_le_right r t)) le_rfl).comp hval_meas
  let I_trunc : ℝ≥0 → α → ℝ := fun r a ↦ ∫ v in Ioc 0 (min r t), (Z v a.val)⁻¹ ∂nnvolume
  have hI_trunc : Measurable (fun q : ℝ≥0 × α ↦ I_trunc q.1 q.2) :=
    measurable_caratheodory_nnreal (f := I_trunc)
      (fun a ↦ (continuous_integral_Ioc_of_forall_integrable
        (integrableOn_inv_discountBase p (hm.continuous_W a.val))).comp
        (continuous_id.min continuous_const))
      fun r ↦ (((isStronglyPredictable_integral_Ioc
        (isStronglyPredictable_inv_discountBase p hm.isFilteredPreBrownian.adapted
          hm.continuous_W)).stronglyAdapted (min r t)).measurable.mono
        (m.ℱ.mono (min_le_right r t)) le_rfl).comp hval_meas
  let J_trunc : ℝ≥0 → α → ℝ := fun r a ↦
    ∑ n ∈ Finset.range (K a), (e a n).elim 0 fun q ↦
      if 0 < q.1 ∧ q.1 ≤ min r t then (Z (min q.1 t) a.val)⁻¹ * q.2 else 0
  have hJ_trunc : Measurable (fun q : ℝ≥0 × α ↦ J_trunc q.1 q.2) :=
    measurable_finset_range_sum (hK_meas.comp measurable_snd) fun n ↦
      measurable_option_elim_prod ((measurable_pi_apply n).comp (he_meas.comp measurable_snd))
        (Measurable.ite
          ((measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
            (measurableSet_le (measurable_fst.comp measurable_fst)
              ((measurable_fst.comp measurable_snd).min measurable_const)))
          (((hZ_trunc.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.comp measurable_snd))).inv).mul (measurable_snd.comp measurable_fst))
          measurable_const)
  let X_trunc : ℝ≥0 → α → ℝ := fun r a ↦ Z (min r t) a.val * (u - p.c * I_trunc r a + J_trunc r a)
  have hX_trunc : Measurable (fun q : ℝ≥0 × α ↦ X_trunc q.1 q.2) :=
    hZ_trunc.mul ((measurable_const.sub (hI_trunc.const_mul p.c)).add hJ_trunc)
  have hX_eq : ∀ (a : α) {r : ℝ≥0}, r ≤ t →
      X_trunc r a = reserveProcess p m.W m.jumpMeasure u r a.val := by
    intro a r hrt
    have hmin : min r t = r := min_eq_left hrt
    have hJ_eq : J_trunc r a =
        ∫ q in (Ioc 0 r ×ˢ (univ : Set ℝ)), (Z q.1 a.val)⁻¹ * q.2 ∂(m.jumpMeasure a.val) := by
      have hres : (μt a.val).restrict (Ioc 0 r ×ˢ (univ : Set ℝ)) =
          (m.jumpMeasure a.val).restrict (Ioc 0 r ×ˢ (univ : Set ℝ)) := by
        rw [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
          inter_eq_self_of_subset_left
            (prod_mono (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hrt)) Subset.rfl)]
      rw [← hres, ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
        hμ_fin_sum a, (integral_finset_range_option_dirac (e a) (Finset.range (K a)) _).2]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      cases e a n with
      | none => rfl
      | some q =>
        dsimp only [Option.elim_some]
        by_cases hmem : q ∈ Ioc 0 r ×ˢ (univ : Set ℝ)
        · have hq1 : 0 < q.1 ∧ q.1 ≤ r := by simpa using hmem
          rw [indicator_of_mem hmem, ite_eq_left (by simp [hmin, hq1]),
            min_eq_left (hq1.2.trans hrt)]
        · rw [indicator_of_notMem hmem, ite_eq_right (by simpa [hmin] using hmem)]
    simp only [X_trunc, I_trunc, hmin, hJ_eq, reserveProcess_apply, Z]
  have hX_meas_at : ∀ r : ℝ≥0, Measurable (fun a : α ↦ X_trunc r a) :=
    fun r ↦ hX_trunc.comp (measurable_const.prodMk measurable_id)
  let B : Set α := {a : α |
    X_trunc 0 a ≤ 0 ∨ X_trunc t a ≤ 0 ∨
    (∃ n : ℕ, n < K a ∧ (e a n).elim (1 : ℝ) (fun q ↦ X_trunc q.1 a) ≤ 0) ∨
    (∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ q₁ < q₂ ∧ (q₂ : ℝ) ≤ t ∧
      (∀ n : ℕ, n < K a →
        (e a n).elim (0 : ℝ) (fun q ↦ if (q₁ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ q₂ then 1 else 0) = 0) ∧
      (∀ k : ℕ, ∃ q : ℚ, q₁ ≤ q ∧ q ≤ q₂ ∧ X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1)))}
  have hB_meas : MeasurableSet B := by
    dsimp only [B]
    have hc0 : Measurable (fun _ : α ↦ (0 : ℝ)) := measurable_const
    rw [ofPred_or]; refine (measurableSet_le (hX_meas_at 0) hc0).union ?_
    rw [ofPred_or]; refine (measurableSet_le (hX_meas_at t) hc0).union ?_
    rw [ofPred_or]; refine MeasurableSet.union ?_ ?_
    · rw [show {a : α | ∃ n : ℕ, n < K a ∧ (e a n).elim (1 : ℝ) (fun q ↦ X_trunc q.1 a) ≤ 0} =
          ⋃ n : ℕ, {a : α | n < K a} ∩
            {a : α | (e a n).elim (0 : ℝ) (fun q ↦ X_trunc q.1 a - 1) + 1 ≤ 0} by
        ext a; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        exact exists_congr fun n ↦ and_congr_right fun _ ↦ by cases e a n <;> simp [sub_add_cancel]]
      exact MeasurableSet.iUnion fun n ↦ (measurableSet_lt measurable_const hK_meas).inter
        (measurableSet_le ((measurable_option_elim_prod ((measurable_pi_apply n).comp he_meas)
          ((hX_trunc.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
            measurable_const)).add measurable_const) hc0)
    · rw [show {a : α | ∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ q₁ < q₂ ∧ (q₂ : ℝ) ≤ t ∧
          (∀ n : ℕ, n < K a →
            (e a n).elim (0 : ℝ) (fun q ↦ if (q₁ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ q₂ then 1 else 0) = 0) ∧
          (∀ k : ℕ, ∃ q : ℚ, q₁ ≤ q ∧ q ≤ q₂ ∧ X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1))} =
          ⋃ q₁ : ℚ, ⋃ q₂ : ℚ, {a : α | 0 ≤ q₁ ∧ q₁ < q₂ ∧ (q₂ : ℝ) ≤ t ∧
            (∀ n : ℕ, n < K a →
              (e a n).elim (0 : ℝ)
                (fun q ↦ if (q₁ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ q₂ then 1 else 0) = 0) ∧
            (∀ k : ℕ, ∃ q : ℚ, q₁ ≤ q ∧ q ≤ q₂ ∧
              X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1))} by
        ext a; simp]
      refine MeasurableSet.iUnion fun q₁ ↦ MeasurableSet.iUnion fun q₂ ↦ ?_
      by_cases hq : 0 ≤ q₁ ∧ q₁ < q₂ ∧ (q₂ : ℝ) ≤ t
      · rw [show {a : α | 0 ≤ q₁ ∧ q₁ < q₂ ∧ (q₂ : ℝ) ≤ t ∧
            (∀ n : ℕ, n < K a →
              (e a n).elim (0 : ℝ)
                (fun q ↦ if (q₁ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ q₂ then 1 else 0) = 0) ∧
            (∀ k : ℕ, ∃ q : ℚ, q₁ ≤ q ∧ q ≤ q₂ ∧
              X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1))} =
            {a : α | ∀ n : ℕ, n < K a →
              (e a n).elim (0 : ℝ)
                (fun q ↦ if (q₁ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ q₂ then 1 else 0) = 0} ∩
            {a : α | ∀ k : ℕ, ∃ q : ℚ, q₁ ≤ q ∧ q ≤ q₂ ∧
              X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1)} by
          ext a; simp [hq]]
        have hdisj : MeasurableSet {a : α | ∀ n : ℕ, n < K a →
            (e a n).elim (0 : ℝ)
              (fun q ↦ if (q₁ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ q₂ then 1 else 0) = 0} := by
          rw [show {a : α | ∀ n : ℕ, n < K a →
              (e a n).elim (0 : ℝ)
                (fun q ↦ if (q₁ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ q₂ then 1 else 0) = 0} =
              ⋂ n : ℕ, ({a : α | K a ≤ n} ∪ {a : α | (e a n).elim (0 : ℝ)
                (fun q ↦ if (q₁ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ q₂ then 1 else 0) = 0}) by
            ext a; simp only [mem_ofPred_eq, mem_iInter, mem_union, imp_iff_not_or, not_lt]]
          refine MeasurableSet.iInter fun n ↦
            (measurableSet_le hK_meas measurable_const).union
              ((measurableSet_singleton (0 : ℝ)).preimage ?_)
          exact measurable_option_elim_prod ((measurable_pi_apply n).comp he_meas) (Measurable.ite
            ((measurableSet_le measurable_const
              (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst))).inter
              (measurableSet_le
                (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst))
                measurable_const)) measurable_const measurable_const)
        refine hdisj.inter ?_
        rw [show {a : α | ∀ k : ℕ, ∃ q : ℚ, q₁ ≤ q ∧ q ≤ q₂ ∧
            X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1)} =
            ⋂ k : ℕ, ⋃ q : ℚ, {a : α | q₁ ≤ q ∧ q ≤ q₂ ∧
              X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1)} by
          ext a; simp]
        refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦ ?_
        by_cases hqq : q₁ ≤ q ∧ q ≤ q₂
        · rw [show {a : α | q₁ ≤ q ∧ q ≤ q₂ ∧ X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1)} =
              {a : α | X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1)} by ext a; simp [hqq]]
          exact measurableSet_lt (hX_meas_at (q : ℝ).toNNReal) measurable_const
        · have hempty :
              {a : α | q₁ ≤ q ∧ q ≤ q₂ ∧ X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1)} =
                (∅ : Set α) := by
            ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2, _⟩; exact hqq ⟨h1, h2⟩
          rw [hempty]; exact MeasurableSet.empty
      · have hempty : {a : α | 0 ≤ q₁ ∧ q₁ < q₂ ∧ (q₂ : ℝ) ≤ t ∧
            (∀ n : ℕ, n < K a →
              (e a n).elim (0 : ℝ)
                (fun q ↦ if (q₁ : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ q₂ then 1 else 0) = 0) ∧
            (∀ k : ℕ, ∃ q : ℚ, q₁ ≤ q ∧ q ≤ q₂ ∧
              X_trunc (q : ℝ).toNNReal a < 1 / ((k : ℝ) + 1))} = (∅ : Set α) := by
          ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, h3, _⟩; exact hq ⟨h1, h2, h3⟩
        rw [hempty]; exact MeasurableSet.empty
  obtain ⟨U, hU_meas, hU_pre⟩ := hB_meas
  refine ⟨U, hU_meas, ?_⟩
  have hsf1 : SigmaFinite (ENNReal.ofReal p.lam • nnvolume) :=
    ⟨⟨⟨fun n ↦ Iic (n : ℝ≥0), fun _ ↦ mem_univ _, fun n ↦ by
      rw [smul_apply, smul_eq_mul, nnvolume_Iic]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top,
      iUnion_eq_univ_iff.mpr fun s ↦ ⟨⌈(s : ℝ)⌉₊, by exact_mod_cast Nat.le_ceil (s : ℝ)⟩⟩⟩⟩
  filter_upwards [(hm.isPoissonRandomMeasure).ae_isIntegerValued,
    (hm.isPoissonRandomMeasure).ae_lt_top (measurableSet_Iic.prod MeasurableSet.univ)
      (prod_measure_Iic_lt_top p.lam ν t),
    (hm.isPoissonRandomMeasure).ae_lt_top (measurableSet_Iic.prod MeasurableSet.univ)
      (prod_measure_Iic_lt_top p.lam ν (t + 1))] with ω hint hfin_t hfin_t1
  have hint_t : (μt ω).IsIntegerValued := Measure.IsIntegerValued.restrict hint
  let a : α := ⟨ω, ⟨⟨by rw [Measure.restrict_apply_univ]; exact hfin_t⟩, hint_t⟩⟩
  rw [show ω ∈ U ↔ a ∈ B by rw [← hU_pre]; rfl]
  let μt1 : Measure (ℝ≥0 × ℝ) := (m.jumpMeasure ω).restrict (Iic (t + 1) ×ˢ (univ : Set ℝ))
  have hfin1 : IsFiniteMeasure μt1 := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_t1⟩
  have hint1 : μt1.IsIntegerValued := Measure.IsIntegerValued.restrict hint
  obtain ⟨e1, -, he1_none, he1_sum⟩ :=
    (measurable_const : Measurable (fun _ : Unit ↦ μt1)).exists_finite_occurrence_enumeration
      (fun _ ↦ hfin1) (fun _ ↦ hint1)
  obtain ⟨k1, hk1⟩ := hint1.exists_eq_natCast MeasurableSet.univ (measure_lt_top _ _)
  have hμ1_fin_sum : μt1 = ∑ n ∈ Finset.range k1, (e1 () n).elim 0 Measure.dirac :=
    measure_eq_finset_range_sum μt1 (e1 ()) k1 hk1 (he1_none ()) (he1_sum ())
  have hne_none : ∀ i : Fin (K a), e a i ≠ none := fun i ↦
    mt (he_none a i).mp (not_le_of_gt (by rw [hK_eq a]; exact_mod_cast i.isLt))
  let τ : Fin (K a) → ℝ≥0 := fun i ↦
    (Option.get (e a i) (Option.isSome_iff_ne_none.mpr (hne_none i))).1
  have he_eq_some : ∀ i : Fin (K a), ∃ y : ℝ, e a i = some (τ i, y) := fun i ↦
    ⟨(Option.get (e a i) (Option.isSome_iff_ne_none.mpr (hne_none i))).2, (Option.some_get _).symm⟩
  have hne_none1 : ∀ i : Fin k1, e1 () i ≠ none := fun i ↦
    mt (he1_none () i).mp (not_le_of_gt (by rw [hk1]; exact_mod_cast i.isLt))
  let F1 : Finset ℝ≥0 := Finset.univ.image fun i : Fin k1 ↦
    (Option.get (e1 () i) (Option.isSome_iff_ne_none.mpr (hne_none1 i))).1
  let f : ℝ≥0 → ℝ := fun r ↦ reserveProcess p m.W m.jumpMeasure u r ω
  have hno_jump_Ioc : ∀ r s : ℝ≥0, r ≤ s → s ≤ t + 1 → (∀ x ∈ F1, ¬ (r < x ∧ x ≤ s)) →
      m.jumpMeasure ω (Ioc r s ×ˢ (univ : Set ℝ)) = 0 := by
    intro r s hrs hst1 hF1
    rw [show m.jumpMeasure ω (Ioc r s ×ˢ (univ : Set ℝ)) = μt1 (Ioc r s ×ˢ (univ : Set ℝ)) by
        rw [Measure.restrict_apply (measurableSet_Ioc.prod MeasurableSet.univ),
          inter_eq_self_of_subset_left
            (prod_mono (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hst1)) Subset.rfl)],
      hμ1_fin_sum, measure_finset_sum_apply _ _ (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    let i : Fin k1 := ⟨n, Finset.mem_range.mp hn⟩
    have hqF1 := Finset.mem_image_of_mem
      (fun j : Fin k1 ↦ (Option.get (e1 () j) (Option.isSome_iff_ne_none.mpr (hne_none1 j))).1)
      (Finset.mem_univ i)
    conv_lhs => rw [← Option.some_get (Option.isSome_iff_ne_none.mpr (hne_none1 i))]
    rw [Option.elim_some, Measure.dirac_apply' _ (measurableSet_Ioc.prod MeasurableSet.univ),
      indicator_of_notMem (by simpa [i] using hF1 _ hqF1)]
  have hrc : ∀ r ∈ Icc 0 t, ContinuousWithinAt f (Ici r) r := by
    intro r hr
    let S_gt : Finset ℝ≥0 := insert (t + 1) (F1.filter (r < ·))
    have hS_gt_ne : S_gt.Nonempty := ⟨t + 1, Finset.mem_insert_self _ _⟩
    let b : ℝ≥0 := S_gt.min' hS_gt_ne
    have hrb : r < b := by
      rcases Finset.mem_insert.mp (S_gt.min'_mem hS_gt_ne) with heq | hbF
      · have : b = t + 1 := heq; rw [this]; exact hr.2.trans_lt (lt_add_one t)
      · exact (Finset.mem_filter.mp hbF).2
    let b₁ : ℝ≥0 := (r + b) / 2
    have hrb₁ : r < b₁ := by
      dsimp [b₁]; rw [lt_div_iff₀ zero_lt_two, mul_two, add_comm r b]; exact add_lt_add_left hrb r
    have hb₁b : b₁ < b := by
      dsimp [b₁]; rw [div_lt_iff₀ zero_lt_two, mul_two, add_comm r b]; exact add_lt_add_right hrb b
    exact continuousWithinAt_reserveProcess_of_no_jump p m.jumpMeasure u (hm.continuous_W ω)
      le_rfl hrb₁ (hno_jump_Ioc r b₁ hrb₁.le
        (hb₁b.le.trans (Finset.min'_le S_gt (t + 1) (Finset.mem_insert_self _ _)))
        fun x hxF ⟨hrx, hxb₁⟩ ↦ hb₁b.not_ge ((Finset.min'_le S_gt x
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxF, hrx⟩))).trans hxb₁))
      self_mem_nhdsWithin
  have hcont_off :
      ∀ r ∈ Icc 0 t, (∀ i : Fin (K a), τ i ≠ r) → ContinuousWithinAt f (Icc 0 t) r := by
    intro r hr hτ_ne
    have hrF1 : r ∉ F1 := fun hr1 ↦ by
      obtain ⟨i1, -, heq1⟩ := Finset.mem_image.mp hr1
      let q := Option.get (e1 () i1) (Option.isSome_iff_ne_none.mpr (hne_none1 i1))
      have hq1_le : Measure.dirac q ≤ μt1 := by
        rw [hμ1_fin_sum]
        have hle := Finset.single_le_sum
          (fun j _ ↦ Measure.zero_le ((e1 () j).elim 0 Measure.dirac))
          (Finset.mem_range.mpr i1.isLt)
        conv_lhs at hle => rw [← Option.some_get (Option.isSome_iff_ne_none.mpr (hne_none1 i1))]
        exact hle
      have hqt : q ∈ Iic t ×ˢ (univ : Set ℝ) := ⟨heq1 ▸ hr.2, trivial⟩
      have hqt1 : q ∈ Iic (t + 1) ×ˢ (univ : Set ℝ) :=
        ⟨(hqt.1 : q.1 ≤ t).trans (le_self_add : t ≤ t + 1), trivial⟩
      have hμt_pos : (1 : ℝ≥0∞) ≤ μt a.val {q} := by
        rw [Measure.restrict_apply (measurableSet_singleton q), singleton_inter_of_mem hqt,
          ← singleton_inter_of_mem hqt1, ← Measure.restrict_apply (measurableSet_singleton q)]
        have hq_mem : q ∈ ({q} : Set (ℝ≥0 × ℝ)) := mem_singleton q
        exact (Measure.dirac_apply_of_mem hq_mem).symm.trans_le (hq1_le {q})
      rw [hμ_fin_sum a, measure_finset_sum_apply _ _ (measurableSet_singleton q)] at hμt_pos
      have hsum0 : ∑ n ∈ Finset.range (K a), (e a n).elim 0 Measure.dirac {q} = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        let j : Fin (K a) := ⟨n, Finset.mem_range.mp hn⟩
        obtain ⟨y, hy⟩ := he_eq_some j
        change ((e a j).elim 0 Measure.dirac) {q} = 0
        rw [hy, Option.elim_some, Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp only [mem_singleton_iff, indicator_apply, Pi.one_apply, ite_eq_right_iff]
        intro hqq'
        exact absurd ((congrArg Prod.fst hqq').trans heq1) (hτ_ne j)
      exact not_le_of_gt zero_lt_one (hsum0 ▸ hμt_pos)
    let S_lt : Finset ℝ≥0 := insert 0 (F1.filter (· < r))
    have hS_lt_ne : S_lt.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    let u₀ : ℝ≥0 := S_lt.max' hS_lt_ne
    have hu₀_mem := S_lt.max'_mem hS_lt_ne
    let S_gt : Finset ℝ≥0 := insert (t + 1) (F1.filter (r < ·))
    have hS_gt_ne : S_gt.Nonempty := ⟨t + 1, Finset.mem_insert_self _ _⟩
    let b₀ : ℝ≥0 := S_gt.min' hS_gt_ne
    have hrb₀ : r < b₀ := by
      rcases Finset.mem_insert.mp (S_gt.min'_mem hS_gt_ne) with heq | hbF
      · have : b₀ = t + 1 := heq; rw [this]; exact hr.2.trans_lt (lt_add_one t)
      · exact (Finset.mem_filter.mp hbF).2
    let b₁ : ℝ≥0 := (r + b₀) / 2
    have hrb₁ : r < b₁ := by
      dsimp [b₁]; rw [lt_div_iff₀ zero_lt_two, mul_two, add_comm r b₀]; exact add_lt_add_left hrb₀ r
    have hb₁b₀ : b₁ < b₀ := by
      dsimp [b₁]; rw [div_lt_iff₀ zero_lt_two, mul_two, add_comm r b₀]
      exact add_lt_add_right hrb₀ b₀
    have hu₀_le_r : u₀ ≤ r := by
      rcases Finset.mem_insert.mp hu₀_mem with h0 | haF
      · have : u₀ = 0 := h0; rw [this]; exact zero_le
      · exact (Finset.mem_filter.mp haF).2.le
    have hev_le_s : ∀ᶠ s in 𝓝[Icc 0 t] r, u₀ ≤ s := by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with rfl | hr0
      · have hu0 : u₀ = 0 := le_antisymm (Finset.max'_le S_lt hS_lt_ne 0 fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with h0 | hx'
          · rw [h0]
          · exact absurd (Finset.mem_filter.mp hx').2
              (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ x))) (zero_le : (0 : ℝ≥0) ≤ u₀)
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ∈ Icc 0 t); exact hu0 ▸ hs.1
      · have hu₀_lt_r : u₀ < r := by
          rcases Finset.mem_insert.mp hu₀_mem with h0 | haF
          · have : u₀ = 0 := h0; rw [this]; exact hr0
          · exact (Finset.mem_filter.mp haF).2
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu₀_lt_r)] with s (hs : u₀ < s)
        exact hs.le
    have hno_u₀b₁ : m.jumpMeasure ω (Ioc u₀ b₁ ×ˢ (univ : Set ℝ)) = 0 := by
      refine hno_jump_Ioc u₀ b₁ (hu₀_le_r.trans hrb₁.le)
        (hb₁b₀.le.trans (Finset.min'_le S_gt (t + 1) (Finset.mem_insert_self _ _)))
        fun x hxF ⟨hux, hxb₁⟩ ↦ ?_
      rcases lt_trichotomy x r with hxr | rfl | hrx
      · exact hux.not_ge
          (Finset.le_max' S_lt x (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxF, hxr⟩)))
      · exact hrF1 hxF
      · exact hb₁b₀.not_ge
          ((Finset.min'_le S_gt x
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxF, hrx⟩))).trans hxb₁)
    exact continuousWithinAt_reserveProcess_of_no_jump p m.jumpMeasure u (hm.continuous_W ω)
      hu₀_le_r hrb₁ hno_u₀b₁ hev_le_s
  have hτ_le_t : ∀ i : Fin (K a), τ i ≤ t := by
    intro i; obtain ⟨y, hy⟩ := he_eq_some i
    have hdirac : Measure.dirac (τ i, y) ≤ μt a.val := by
      rw [hμ_fin_sum a]
      have hle := Finset.single_le_sum (fun j _ ↦ Measure.zero_le ((e a j).elim 0 Measure.dirac))
        (Finset.mem_range.mpr i.isLt)
      simpa [hy] using hle
    by_contra hnot
    have h1 : (1 : ℝ≥0∞) ≤ μt a.val (Iic t ×ˢ (univ : Set ℝ))ᶜ := by
      have hd := hdirac (Iic t ×ˢ (univ : Set ℝ))ᶜ
      rw [Measure.dirac_apply_of_mem (by simpa using hnot)] at hd; exact hd
    have h0 : μt a.val (Iic t ×ˢ (univ : Set ℝ))ᶜ = 0 := by
      rw [Measure.restrict_apply (measurableSet_Iic.prod MeasurableSet.univ).compl,
        compl_inter_self, measure_empty]
    rw [h0] at h1
    exact not_le_of_gt zero_lt_one h1
  change hittingAfter (fun r (_ : Unit) ↦ f r) (Iic 0) 0 () ≤ t ↔ a ∈ B
  dsimp only [B, mem_ofPred_eq]
  rw [hittingAfter_le_iff_of_rightContinuous_of_finite_jumps hrc τ hcont_off,
    hX_eq a (zero_le : (0 : ℝ≥0) ≤ t), hX_eq a le_rfl]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_))
  · rw [Fin.exists_iff]
    refine exists_congr fun i ↦ ⟨fun ⟨hi, hτt, hf⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hX⟩ ↦
      ⟨hi, hτ_le_t ⟨i, hi⟩, ?_⟩⟩
    · obtain ⟨y, hy⟩ := he_eq_some ⟨i, hi⟩
      rw [hy, Option.elim_some, hX_eq a hτt]; exact hf
    · obtain ⟨y, hy⟩ := he_eq_some ⟨i, hi⟩
      rw [hy, Option.elim_some, hX_eq a (hτ_le_t ⟨i, hi⟩)] at hX; exact hX
  · refine exists_congr fun q₁ ↦ exists_congr fun q₂ ↦
      and_congr_right fun hq₁0 ↦ and_congr_right fun hq₁₂ ↦ and_congr_right fun hq₂t ↦ ?_
    refine and_congr (by
      simp only [Fin.forall_iff]
      exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
        obtain ⟨y, hy⟩ := he_eq_some ⟨i, hi⟩
        rw [hy, Option.elim_some]; split_ifs <;> simp_all) ?_
    refine forall_congr' fun k ↦ exists_congr fun q ↦
      and_congr_right fun _ ↦ and_congr_right fun hqq₂ ↦ ?_
    have hqt : (q : ℝ).toNNReal ≤ t := by
      refine NNReal.coe_le_coe.mp ?_
      by_cases hq0 : (0 : ℝ) ≤ q
      · rw [Real.coe_toNNReal _ hq0]; exact (Rat.cast_le.mpr hqq₂).trans hq₂t
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hq0), NNReal.coe_zero]; exact t.coe_nonneg
    rw [hX_eq a hqt]

theorem nullMeasurableSet_ruinTime_le [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} [IsFiniteMeasure ν] {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) (t : ℝ≥0) :
    NullMeasurableSet {ω | ruinTime p m.W m.jumpMeasure u ω ≤ t} m.P := by
  obtain ⟨U, hU_meas, hU_ae⟩ := exists_measurableSet_ae_eq_ruinTime_le hm u t
  exact (m.ℱ.le t U hU_meas).nullMeasurableSet.congr hU_ae.symm

theorem isStoppingTime_ruinTime_nullAugment [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} [IsFiniteMeasure ν] {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) :
    IsStoppingTime (m.ℱ.nullAugment m.P) (ruinTime p m.W m.jumpMeasure u) := fun t ↦ by
  rw [Filtration.measurableSet_nullAugment_iff]
  exact exists_measurableSet_ae_eq_ruinTime_le hm u t

/-- Finite-horizon survival probability $\Phi(u, t) := \mathbf{P}(\tau^u > t)$. -/
def survivalProb [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) (t : ℝ≥0) : ℝ :=
  m.P.real {ω | (t : ℝ≥0∞) < ruinTime p m.W m.jumpMeasure u ω}

theorem survivalProb_def [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) (t : ℝ≥0) :
    survivalProb p m u t = m.P.real {ω | (t : ℝ≥0∞) < ruinTime p m.W m.jumpMeasure u ω} := rfl

@[simp, grind =]
theorem survivalProb_apply [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) (t : ℝ≥0) :
    survivalProb p m u t = m.P.real {ω | (t : ℝ≥0∞) < ruinTime p m.W m.jumpMeasure u ω} := rfl

/-- Finite-horizon ruin probability $\Psi(u, t) := \mathbf{P}(\tau^u \le t)$. -/
def ruinProb [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) (t : ℝ≥0) : ℝ :=
  m.P.real {ω | ruinTime p m.W m.jumpMeasure u ω ≤ t}

theorem ruinProb_def [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) (t : ℝ≥0) :
    ruinProb p m u t = m.P.real {ω | ruinTime p m.W m.jumpMeasure u ω ≤ t} := rfl

@[simp, grind =]
theorem ruinProb_apply [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) (t : ℝ≥0) :
    ruinProb p m u t = m.P.real {ω | ruinTime p m.W m.jumpMeasure u ω ≤ t} := rfl

theorem survivalProb_nonneg [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) (t : ℝ≥0) : 0 ≤ survivalProb p m u t := measureReal_nonneg

theorem survivalProb_le_one [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] (u : ℝ) (t : ℝ≥0) : survivalProb p m u t ≤ 1 := measureReal_le_one

theorem ruinProb_nonneg [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) (t : ℝ≥0) : 0 ≤ ruinProb p m u t := measureReal_nonneg

theorem ruinProb_le_one [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] (u : ℝ) (t : ℝ≥0) : ruinProb p m u t ≤ 1 := measureReal_le_one

theorem survivalProb_add_ruinProb_of_isFiniteMeasure [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} [IsFiniteMeasure ν] {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) (t : ℝ≥0) :
    survivalProb p m u t + ruinProb p m u t = 1 := by
  have := hm.isProbabilityMeasure
  let s : Set Ω := {ω | ruinTime p m.W m.jumpMeasure u ω ≤ t}
  have hs : NullMeasurableSet s m.P := nullMeasurableSet_ruinTime_le hm u t
  have hcompl : {ω | (t : ℝ≥0∞) < ruinTime p m.W m.jumpMeasure u ω} = sᶜ := by
    ext ω; simp only [s, mem_compl_iff, mem_ofPred_eq, not_le]
  have hadd := congrArg ENNReal.toReal (measure_add_measure_compl₀ hs (μ := m.P))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_one] at hadd
  simp only [survivalProb_apply, ruinProb_apply, hcompl, Measure.real_def]
  linarith

theorem survivalProb_add_ruinProb [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) (t : ℝ≥0) :
    survivalProb p m u t + ruinProb p m u t = 1 := by
  have := hν.isProbabilityMeasure
  exact survivalProb_add_ruinProb_of_isFiniteMeasure hm u t

theorem ruinProb_mono_right [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] (u : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    ruinProb p m u s ≤ ruinProb p m u t :=
  measureReal_mono fun _ (hω : ruinTime p m.W m.jumpMeasure u _ ≤ s) ↦
    hω.trans (ENNReal.coe_le_coe.mpr hst)

theorem ruinProb_antitone_initial [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (t : ℝ≥0) :
    ruinProb p m u₂ t ≤ ruinProb p m u₁ t :=
  measureReal_mono fun ω (hω : ruinTime p m.W m.jumpMeasure u₂ ω ≤ t) ↦
    (ruinTime_mono_initial p m.W m.jumpMeasure hu ω).trans hω

theorem survivalProb_mono_initial [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) (t : ℝ≥0) :
    survivalProb p m u₁ t ≤ survivalProb p m u₂ t :=
  measureReal_mono fun ω (hω : (t : ℝ≥0∞) < ruinTime p m.W m.jumpMeasure u₁ ω) ↦
    lt_of_lt_of_le hω (ruinTime_mono_initial p m.W m.jumpMeasure hu ω)

theorem survivalProb_antitone_right [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] (u : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    survivalProb p m u t ≤ survivalProb p m u s :=
  measureReal_mono fun _ (hω : (t : ℝ≥0∞) < ruinTime p m.W m.jumpMeasure u _) ↦
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) hω

theorem ruinProb_eq_one_of_nonpos [MeasurableSpace Ω] {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) {u : ℝ} (hu : u ≤ 0) (t : ℝ≥0) :
    ruinProb p m u t = 1 := by
  have := hm.isProbabilityMeasure
  rw [ruinProb_apply, show {ω | ruinTime p m.W m.jumpMeasure u ω ≤ t} = univ by
    ext ω; rw [mem_ofPred_eq, ruinTime_eq_zero_of_nonpos hu (hm.eval_zero_W ω)]; simp]
  simp [Measure.real_def]

theorem survivalProb_eq_zero_of_nonpos [MeasurableSpace Ω] {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) {u : ℝ} (hu : u ≤ 0) (t : ℝ≥0) :
    survivalProb p m u t = 0 := by
  rw [survivalProb_apply, show {ω | (t : ℝ≥0∞) < ruinTime p m.W m.jumpMeasure u ω} = ∅ by
    ext ω; rw [mem_ofPred_eq, ruinTime_eq_zero_of_nonpos hu (hm.eval_zero_W ω)]; simp,
    measureReal_empty]

/-! #### Infinite-Horizon Ruin/Survival Probabilities and Boundary Limit $\Phi(0+) = 0$ -/

/-- Infinite-horizon survival probability $\Phi(u) := \mathbf{P}(\tau^u = \infty)$. -/
def infSurvivalProb [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) : ℝ :=
  m.P.real {ω | ruinTime p m.W m.jumpMeasure u ω = ⊤}

theorem infSurvivalProb_def [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) :
    infSurvivalProb p m u = m.P.real {ω | ruinTime p m.W m.jumpMeasure u ω = ⊤} := rfl

@[simp, grind =]
theorem infSurvivalProb_apply [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) :
    infSurvivalProb p m u = m.P.real {ω | ruinTime p m.W m.jumpMeasure u ω = ⊤} := rfl

/-- Infinite-horizon ruin probability $\Psi(u) := \mathbf{P}(\tau^u < \infty)$. -/
def infRuinProb [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) : ℝ :=
  m.P.real {ω | ruinTime p m.W m.jumpMeasure u ω < ⊤}

theorem infRuinProb_def [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) :
    infRuinProb p m u = m.P.real {ω | ruinTime p m.W m.jumpMeasure u ω < ⊤} := rfl

@[simp, grind =]
theorem infRuinProb_apply [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) :
    infRuinProb p m u = m.P.real {ω | ruinTime p m.W m.jumpMeasure u ω < ⊤} := rfl

theorem infSurvivalProb_nonneg [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) : 0 ≤ infSurvivalProb p m u := measureReal_nonneg

theorem infSurvivalProb_le_one [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] (u : ℝ) : infSurvivalProb p m u ≤ 1 := measureReal_le_one

theorem infRuinProb_nonneg [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    (u : ℝ) : 0 ≤ infRuinProb p m u := measureReal_nonneg

theorem infRuinProb_le_one [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] (u : ℝ) : infRuinProb p m u ≤ 1 := measureReal_le_one

theorem nullMeasurableSet_ruinTime_lt_top [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} [IsFiniteMeasure ν] {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) :
    NullMeasurableSet {ω | ruinTime p m.W m.jumpMeasure u ω < ⊤} m.P := by
  have heq : {ω | ruinTime p m.W m.jumpMeasure u ω < ⊤} =
      ⋃ n : ℕ, {ω | ruinTime p m.W m.jumpMeasure u ω ≤ (n : ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_ge (ruinTime p m.W m.jumpMeasure u ω).toNNReal
      refine ⟨n, ?_⟩
      calc ruinTime p m.W m.jumpMeasure u ω
          = ((ruinTime p m.W m.jumpMeasure u ω).toNNReal : ℝ≥0∞) :=
            (ENNReal.coe_toNNReal hlt.ne).symm
        _ ≤ (n : ℝ≥0) := ENNReal.coe_le_coe.mpr hn
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn ENNReal.coe_lt_top
  rw [heq]
  exact NullMeasurableSet.iUnion fun n ↦ nullMeasurableSet_ruinTime_le hm u n

theorem infSurvivalProb_add_infRuinProb [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) :
    infSurvivalProb p m u + infRuinProb p m u = 1 := by
  have := hν.isProbabilityMeasure
  have := hm.isProbabilityMeasure
  let s : Set Ω := {ω | ruinTime p m.W m.jumpMeasure u ω < ⊤}
  have hs : NullMeasurableSet s m.P := nullMeasurableSet_ruinTime_lt_top hm u
  have hcompl : {ω | ruinTime p m.W m.jumpMeasure u ω = ⊤} = sᶜ := by
    ext ω
    simp only [s, mem_ofPred_eq, mem_compl_iff, not_lt, top_le_iff]
  have hadd := congrArg ENNReal.toReal (measure_add_measure_compl₀ hs (μ := m.P))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_one] at hadd
  simp only [infSurvivalProb_apply, infRuinProb_apply, hcompl, Measure.real_def]
  linarith

theorem infSurvivalProb_mono_initial [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    infSurvivalProb p m u₁ ≤ infSurvivalProb p m u₂ :=
  measureReal_mono fun ω (hω : ruinTime p m.W m.jumpMeasure u₁ ω = ⊤) ↦
    top_unique (hω ▸ ruinTime_mono_initial p m.W m.jumpMeasure hu ω)

theorem infRuinProb_antitone_initial [MeasurableSpace Ω] (p : AnnuityParams) (m : ReserveModel Ω)
    [IsProbabilityMeasure m.P] {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    infRuinProb p m u₂ ≤ infRuinProb p m u₁ :=
  measureReal_mono fun ω (hω : ruinTime p m.W m.jumpMeasure u₂ ω < ⊤) ↦
    lt_of_le_of_lt (ruinTime_mono_initial p m.W m.jumpMeasure hu ω) hω

theorem infRuinProb_eq_one_of_nonpos [MeasurableSpace Ω] {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) {u : ℝ} (hu : u ≤ 0) :
    infRuinProb p m u = 1 := by
  have := hm.isProbabilityMeasure
  rw [infRuinProb_apply, show {ω | ruinTime p m.W m.jumpMeasure u ω < ⊤} = univ by
    ext ω; rw [mem_ofPred_eq, ruinTime_eq_zero_of_nonpos hu (hm.eval_zero_W ω)]; simp]
  simp [Measure.real_def]

theorem infSurvivalProb_eq_zero_of_nonpos [MeasurableSpace Ω] {p : AnnuityParams} {ν : Measure ℝ}
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) {u : ℝ} (hu : u ≤ 0) :
    infSurvivalProb p m u = 0 := by
  rw [infSurvivalProb_apply, show {ω | ruinTime p m.W m.jumpMeasure u ω = ⊤} = ∅ by
    ext ω; rw [mem_ofPred_eq, ruinTime_eq_zero_of_nonpos hu (hm.eval_zero_W ω)]; simp,
    measureReal_empty]

theorem tendsto_ruinProb_atTop_infRuinProb [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ ruinProb p m u t) atTop (𝓝 (infRuinProb p m u)) := by
  have := hν.isProbabilityMeasure
  have := hm.isProbabilityMeasure
  let E : ℕ → Set Ω := fun n ↦ {ω | ruinTime p m.W m.jumpMeasure u ω ≤ (n : ℝ≥0)}
  have hU : ∀ n : ℕ, ∃ U : Set Ω, MeasurableSet U ∧ E n =ᵐ[m.P] U := fun n ↦ by
    obtain ⟨U, hU_m, hU_ae⟩ := exists_measurableSet_ae_eq_ruinTime_le hm u n
    exact ⟨U, m.ℱ.le n U hU_m, hU_ae⟩
  choose U hU_m hU_ae using hU
  let V : ℕ → Set Ω := fun n ↦ ⋃ k ∈ Iic n, U k
  have hV_m : ∀ n, MeasurableSet (V n) :=
    fun n ↦ MeasurableSet.biUnion (to_countable _) fun k _ ↦ hU_m k
  have hV_mono : Monotone V := fun m₁ m₂ hm₁₂ ω hω ↦ by
    simp only [V, mem_iUnion, mem_Iic] at hω ⊢
    obtain ⟨k, hk, hωk⟩ := hω
    exact ⟨k, hk.trans hm₁₂, hωk⟩
  have hE_mono : Monotone E := fun m₁ m₂ hm₁₂ ω (hω : ruinTime p m.W m.jumpMeasure u ω ≤ m₁) ↦
    hω.trans (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hm₁₂))
  have hEV_ae : ∀ n, E n =ᵐ[m.P] V n := fun n ↦ by
    have hEn : E n = ⋃ k ∈ Iic n, E k := by
      ext ω; simp only [mem_iUnion, mem_Iic]
      exact ⟨fun h ↦ ⟨n, le_rfl, h⟩, fun ⟨k, hk, hωk⟩ ↦ hE_mono hk hωk⟩
    rw [hEn]
    exact EventuallyEqSet.countable_bUnion (to_countable _) fun k _ ↦ hU_ae k
  have hUnion : (⋃ n : ℕ, E n) = {ω | ruinTime p m.W m.jumpMeasure u ω < ⊤} := by
    ext ω
    simp only [E, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩; exact lt_of_le_of_lt hn ENNReal.coe_lt_top
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_ge (ruinTime p m.W m.jumpMeasure u ω).toNNReal
      refine ⟨n, ?_⟩
      calc ruinTime p m.W m.jumpMeasure u ω
          = ((ruinTime p m.W m.jumpMeasure u ω).toNNReal : ℝ≥0∞) :=
            (ENNReal.coe_toNNReal hlt.ne).symm
        _ ≤ (n : ℝ≥0) := ENNReal.coe_le_coe.mpr hn
  have hlim_V : Tendsto (fun n : ℕ ↦ (m.P (V n)).toReal) atTop
      (𝓝 (m.P (⋃ n : ℕ, V n)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top m.P _)).tendsto.comp
      (tendsto_measure_iUnion_atTop hV_mono)
  have hUnion_ae : (⋃ n : ℕ, E n) =ᵐ[m.P] (⋃ n : ℕ, V n) :=
    EventuallyEqSet.countable_iUnion hEV_ae
  have hlim_nat : Tendsto (fun n : ℕ ↦ ruinProb p m u n) atTop (𝓝 (infRuinProb p m u)) := by
    rw [infRuinProb_apply, ← hUnion, Measure.real_def, measure_congr hUnion_ae]
    refine hlim_V.congr fun n ↦ ?_
    rw [ruinProb_apply, Measure.real_def, measure_congr (hEV_ae n)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_nat ε hε
  refine ⟨(N : ℝ≥0), fun t ht ↦ ?_⟩
  have hN_le : ruinProb p m u N ≤ ruinProb p m u t := ruinProb_mono_right p m u ht
  have ht_le : ruinProb p m u t ≤ infRuinProb p m u := by
    rw [ruinProb_apply, infRuinProb_apply]
    exact measureReal_mono fun ω (hω : ruinTime p m.W m.jumpMeasure u ω ≤ t) ↦
      lt_of_le_of_lt hω ENNReal.coe_lt_top
  have hN_dist : |ruinProb p m u N - infRuinProb p m u| < ε := hN N le_rfl
  rw [abs_lt] at hN_dist
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem tendsto_survivalProb_atTop_infSurvivalProb [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) (u : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ survivalProb p m u t) atTop (𝓝 (infSurvivalProb p m u)) := by
  have h1 : (fun t : ℝ≥0 ↦ survivalProb p m u t) = fun t ↦ 1 - ruinProb p m u t := by
    ext t; linarith [survivalProb_add_ruinProb hν hm u t]
  have h2 : infSurvivalProb p m u = 1 - infRuinProb p m u := by
    linarith [infSurvivalProb_add_infRuinProb hν hm u]
  rw [h1, h2]
  exact tendsto_const_nhds.sub (tendsto_ruinProb_atTop_infRuinProb hν hm u)

private lemma ae_jumpMeasure_nonneg_marks [MeasurableSpace Ω]
    {p : AnnuityParams} {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω}
    (hm : IsValidReserveModel p ν m) :
    ∀ᵐ ω ∂m.P, m.jumpMeasure ω ((univ : Set ℝ≥0) ×ˢ Iio 0) = 0 := by
  have := hν.isProbabilityMeasure
  let A : Set (ℝ≥0 × ℝ) := (univ : Set ℝ≥0) ×ˢ Iio 0
  have hA : MeasurableSet A := MeasurableSet.univ.prod measurableSet_Iio
  have hΛ : ((ENNReal.ofReal p.lam • nnvolume).prod ν) A = 0 := by
    rw [Measure.prod_prod, measure_mono_null (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0)
      hν.measure_Iic_zero, mul_zero]
  have hlaw := (hm.isPoissonRandomMeasure).hasLaw hA (by rw [hΛ]; exact ENNReal.zero_lt_top)
  rw [hΛ] at hlaw
  have hzero : m.P {ω | m.jumpMeasure ω A ≠ 0} = 0 := by
    have hmeas : Measurable (fun ω ↦ m.jumpMeasure ω A) :=
      (Measure.measurable_coe hA).comp hm.isPoissonRandomMeasure.measurable
    have hpre : {ω | m.jumpMeasure ω A ≠ 0} = (fun ω ↦ m.jumpMeasure ω A) ⁻¹' {0}ᶜ := rfl
    rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton (0 : ℝ≥0∞)).compl,
      hlaw.map_eq]
    simp
  exact ae_iff.mpr hzero

/-- **Section 3, Lemma 3 (Zero-Capital Boundary Limit)**: $\Phi(0+) = \Phi(0) = 0$. -/
theorem tendsto_infSurvivalProb_nhdsGT [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) :
    Tendsto (infSurvivalProb p m) (𝓝[>] 0) (𝓝 0) := by
  have := hν.isProbabilityMeasure
  have := hm.isProbabilityMeasure
  have hsf : SigmaFinite (ENNReal.ofReal p.lam • nnvolume) :=
    ⟨⟨⟨fun n ↦ Iic (n : ℝ≥0), fun _ ↦ mem_univ _, fun n ↦ by
      rw [smul_apply, smul_eq_mul, nnvolume_Iic]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top,
      iUnion_eq_univ_iff.mpr fun s ↦ ⟨⌈(s : ℝ)⌉₊, by exact_mod_cast Nat.le_ceil (s : ℝ)⟩⟩⟩⟩
  have hae_key : ∀ᵐ ω ∂m.P, ∃ I > 0, ∀ u : ℝ, 0 < u →
      ruinTime p m.W m.jumpMeasure u ω = ⊤ → I ≤ u := by
    filter_upwards [ae_forall_jumpTime_pos_lt_top hp hν hm,
      (hm.isPoissonRandomMeasure).ae_isIntegerValued,
      ae_jumpMeasure_nonneg_marks hν hm] with ω hT hint hnonneg
    obtain ⟨hT_pos, hT_lt⟩ := hT 0
    let t₁ : ℝ≥0 := (jumpTime m.jumpMeasure 0 ω).toNNReal
    have ht₁_coe : (t₁ : ℝ≥0∞) = jumpTime m.jumpMeasure 0 ω :=
      ENNReal.coe_toNNReal hT_lt.ne
    have ht₁_pos : 0 < t₁ := ENNReal.coe_lt_coe.mp (ht₁_coe ▸ hT_pos)
    let I : ℝ := p.c * ∫ r in Ioc 0 t₁, (discountBase p m.W r ω)⁻¹ ∂nnvolume
    have hI_pos : 0 < I := by
      refine mul_pos hp.c_pos ?_
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (.of_forall fun r ↦ inv_nonneg.mpr (discountBase_nonneg p m.W r ω))
        (integrableOn_inv_discountBase p (hm.continuous_W ω) t₁)]
      have hsub : Ioc (0 : ℝ≥0) t₁ ⊆
          Function.support (fun r : ℝ≥0 ↦ (discountBase p m.W r ω)⁻¹) ∩ Ioc 0 t₁ :=
        fun r hr ↦ ⟨inv_ne_zero (discountBase_ne_zero p m.W r ω), hr⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [nnvolume_Ioc, tsub_zero, ENNReal.coe_pos]
      exact ht₁_pos
    refine ⟨I, hI_pos, fun u _ hu_top ↦ ?_⟩
    have hmin := min_ruinTime_jumpTime_zero_eq (p := p) (W := m.W)
      (jumpMeasure := m.jumpMeasure) (u := u) (hm.continuous_W ω) hint hnonneg
    rw [hu_top, min_eq_right le_top, ← ht₁_coe] at hmin
    have ht₁_le_hat : (t₁ : ℝ≥0∞) ≤ hittingAfter (reserveHat p m.W u) (Iic 0) 0 ω :=
      hmin ▸ min_le_left _ _
    have hhat_nonneg : 0 ≤ reserveHat p m.W u t₁ ω := by
      by_contra hneg
      push Not at hneg
      have hle : hittingAfter (reserveHat p m.W u) (Iic 0) 0 ω ≤ (t₁ : ℝ≥0∞) :=
        hittingAfter_le_of_mem bot_le (show reserveHat p m.W u t₁ ω ∈ Iic (0 : ℝ) from hneg.le)
      have heq_t₁ : hittingAfter (reserveHat p m.W u) (Iic 0) 0 ω = (t₁ : ℝ≥0∞) :=
        le_antisymm hle ht₁_le_hat
      have hcont_hat : Continuous (fun s ↦ reserveHat p m.W u s ω) :=
        continuous_reserveHat p u (hm.continuous_W ω)
      obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhds_iff.mp
        (hcont_hat.continuousAt.eventually (Iio_mem_nhds hneg))
      let s₀ : ℝ≥0 := max 0 (t₁ - Real.toNNReal (δ / 2))
      have hs₀_lt : s₀ < t₁ := by
        refine max_lt ht₁_pos ?_
        exact tsub_lt_self ht₁_pos (Real.toNNReal_pos.mpr (half_pos hδ_pos))
      have hs₀_dist : dist s₀ t₁ < δ := by
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hs₀_lt.le)),
          neg_sub]
        have h1 : (t₁ : ℝ) - (Real.toNNReal (δ / 2) : ℝ) ≤ (s₀ : ℝ) := by
          have hsub_le : t₁ - Real.toNNReal (δ / 2) ≤ s₀ := le_max_right _ _
          have hcoe := NNReal.coe_le_coe.mpr hsub_le
          rcases le_total (Real.toNNReal (δ / 2)) t₁ with (hle' : _ ≤ t₁) | (hlt' : t₁ ≤ _)
          · rwa [NNReal.coe_sub hle'] at hcoe
          · rw [tsub_eq_zero_of_le hlt', NNReal.coe_zero] at hcoe
            linarith [NNReal.coe_le_coe.mpr hlt']
        rw [Real.coe_toNNReal _ (half_pos hδ_pos).le] at h1
        linarith
      have hle_s₀ : hittingAfter (reserveHat p m.W u) (Iic 0) 0 ω ≤ (s₀ : ℝ≥0∞) :=
        hittingAfter_le_of_mem bot_le
          (show reserveHat p m.W u s₀ ω ∈ Iic (0 : ℝ) from (hδ_mem hs₀_dist).le)
      exact hs₀_lt.not_ge (ENNReal.coe_le_coe.mp (heq_t₁ ▸ hle_s₀))
    rw [reserveHat_apply] at hhat_nonneg
    have hbracket : 0 ≤ u - p.c * ∫ r in Ioc 0 t₁, (discountBase p m.W r ω)⁻¹ ∂nnvolume :=
      nonneg_of_mul_nonneg_right hhat_nonneg (discountBase_pos p m.W t₁ ω)
    linarith [show I = p.c * ∫ r in Ioc 0 t₁, (discountBase p m.W r ω)⁻¹ ∂nnvolume from rfl]
  let A : ℕ → Set Ω := fun n ↦ {ω | ruinTime p m.W m.jumpMeasure (1 / ((n : ℝ) + 1)) ω = ⊤}
  have hA_anti : Antitone A := fun m₁ m₂ hm₁₂ ω (hω : ruinTime _ _ _ _ ω = ⊤) ↦
    top_unique (hω ▸ ruinTime_mono_initial p m.W m.jumpMeasure
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm₁₂ 1)) ω)
  have hU : ∀ n : ℕ, ∃ U : Set Ω, MeasurableSet U ∧ A n =ᵐ[m.P] U := fun n ↦ by
    have hlt_ae : {ω | ruinTime p m.W m.jumpMeasure (1 / ((n : ℝ) + 1)) ω < ⊤} =ᵐ[m.P]
        ⋃ k : ℕ, (exists_measurableSet_ae_eq_ruinTime_le hm
          (1 / ((n : ℝ) + 1)) (k : ℝ≥0)).choose := by
      have heq : {ω | ruinTime p m.W m.jumpMeasure (1 / ((n : ℝ) + 1)) ω < ⊤} =
          ⋃ k : ℕ, {ω | ruinTime p m.W m.jumpMeasure (1 / ((n : ℝ) + 1)) ω ≤ (k : ℝ≥0)} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨k, hk⟩ := exists_nat_ge
            (ruinTime p m.W m.jumpMeasure (1 / ((n : ℝ) + 1)) ω).toNNReal
          refine ⟨k, ?_⟩
          calc ruinTime p m.W m.jumpMeasure (1 / ((n : ℝ) + 1)) ω
              = ((ruinTime p m.W m.jumpMeasure (1 / ((n : ℝ) + 1)) ω).toNNReal : ℝ≥0∞) :=
                (ENNReal.coe_toNNReal hlt.ne).symm
            _ ≤ (k : ℝ≥0) := ENNReal.coe_le_coe.mpr hk
        · rintro ⟨k, hk⟩; exact lt_of_le_of_lt hk ENNReal.coe_lt_top
      rw [heq]
      exact EventuallyEqSet.countable_iUnion fun k ↦
        (exists_measurableSet_ae_eq_ruinTime_le hm (1 / ((n : ℝ) + 1)) (k : ℝ≥0)).choose_spec.2
    refine ⟨(⋃ k : ℕ, (exists_measurableSet_ae_eq_ruinTime_le hm
        (1 / ((n : ℝ) + 1)) (k : ℝ≥0)).choose)ᶜ,
      (MeasurableSet.iUnion fun k : ℕ ↦ m.ℱ.le (k : ℝ≥0) _
        (exists_measurableSet_ae_eq_ruinTime_le hm
          (1 / ((n : ℝ) + 1)) (k : ℝ≥0)).choose_spec.1).compl, ?_⟩
    have hAc : A n = {ω | ruinTime p m.W m.jumpMeasure (1 / ((n : ℝ) + 1)) ω < ⊤}ᶜ := by
      ext ω
      simp only [A, mem_ofPred_eq, mem_compl_iff, not_lt, top_le_iff]
    rw [hAc]
    exact hlt_ae.compl
  choose U hU_m hU_ae using hU
  let V : ℕ → Set Ω := fun n ↦ ⋂ k ∈ Iic n, U k
  have hV_m : ∀ n, MeasurableSet (V n) :=
    fun n ↦ MeasurableSet.biInter (to_countable _) fun k _ ↦ hU_m k
  have hV_anti : Antitone V := fun m₁ m₂ hm₁₂ ω hω ↦ by
    simp only [V, mem_iInter, mem_Iic] at hω ⊢
    exact fun k hk ↦ hω k (hk.trans hm₁₂)
  have hAV_ae : ∀ n, A n =ᵐ[m.P] V n := fun n ↦ by
    have hAn : A n = ⋂ k ∈ Iic n, A k := by
      ext ω; simp only [mem_iInter, mem_Iic]
      exact ⟨fun h k hk ↦ hA_anti hk h, fun h ↦ h n le_rfl⟩
    rw [hAn]
    exact EventuallyEqSet.countable_bInter (to_countable _) fun k _ ↦ hU_ae k
  have hInter_null : m.P (⋂ n : ℕ, V n) = 0 := by
    have hsub : ∀ᵐ ω ∂m.P, ω ∉ ⋂ n : ℕ, V n := by
      filter_upwards [hae_key, EventuallyEqSet.countable_iInter hAV_ae] with
        ω ⟨I, hI_pos, hI⟩ hmem_iff hmem
      have hmemA : ω ∈ ⋂ n : ℕ, A n :=
        hmem_iff.mpr hmem
      have hle_I : ∀ n : ℕ, I ≤ 1 / ((n : ℝ) + 1) :=
        fun n ↦ hI (1 / ((n : ℝ) + 1)) (by positivity) (mem_iInter.mp hmemA n)
      have hI_nonpos : I ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hle_I
      exact hI_pos.not_ge hI_nonpos
    have hcompl : (⋂ n : ℕ, V n) = {ω | ¬ ω ∉ ⋂ n : ℕ, V n} := by ext ω; simp
    rw [hcompl]
    exact ae_iff.mp hsub
  have hlim_V : Tendsto (fun n : ℕ ↦ (m.P (V n)).toReal) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuousAt_toReal (measure_ne_top m.P _)).tendsto.comp
      (tendsto_measure_iInter_atTop (fun n ↦ (hV_m n).nullMeasurableSet) hV_anti
        ⟨0, measure_ne_top m.P _⟩)
    simpa only [hInter_null, ENNReal.toReal_zero, Function.comp_def] using h1
  have hlim_nat : Tendsto (fun n : ℕ ↦ infSurvivalProb p m (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine hlim_V.congr fun n ↦ ?_
    rw [infSurvivalProb_apply, Measure.real_def, measure_congr (hAV_ae n)]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_nat ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun u (hu_pos : 0 < u) hu_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hu_dist
  have hle_N : infSurvivalProb p m u ≤ infSurvivalProb p m (1 / ((N : ℝ) + 1)) :=
    infSurvivalProb_mono_initial p m hu_dist.le
  have hN_lt : infSurvivalProb p m (1 / ((N : ℝ) + 1)) < ε := by
    have h1 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (infSurvivalProb_nonneg p m _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (infSurvivalProb_nonneg p m u)]
  exact hle_N.trans_lt hN_lt

end RuinAndSurvival


end Papers.arxiv_2601_01447

end

end

