module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Routh, Shuyang Bai, "Heavy Tailed
   Homogeneous Structural Causal Models", arXiv:2604.04118, https://arxiv.org/abs/2604.04118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04118.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Pareto Tail Measure and Univariate Regular Variation Vague Convergence

Formalization of the Pareto tail measure `ν_α` on `(0, ∞)` and Lemma  of
`main.tex` (Supplementary Material, lines 543–554), characterizing
positive regularly varying random variables (`RV_+(α)`) via vague convergence of normalized tail
measures on Borel sets separated from the origin.

## Main declarations

- `Papers.arxiv_2604_04118.paretoTailMeasure`,
  `Papers.arxiv_2604_04118.paretoTailMeasure_Ioi`,
  `Papers.arxiv_2604_04118.paretoTailMeasure_Ioc`: the Pareto tail measure
  `ν_α(A) = ∫_{A ∩ (0, ∞)} α t^{-α - 1} dt` on `(0, ∞)` and its interval evaluations.
- `Papers.arxiv_2604_04118.IsRVPos.eventually_tail_pos`,
  `Papers.arxiv_2604_04118.IsRVPos.tendsto_tail_Ioi_div`,
  `Papers.arxiv_2604_04118.IsRVPos.tendsto_tail_Ioc_div`: univariate tail ratio limits.
- `Papers.arxiv_2604_04118.vagueTendsto_paretoTailMeasure_iff_isRVPos`: Lemma
  characterizing `RV_+(α)` via vague convergence on Borel sets separated from `0`.

## Source correspondence

- `main.tex` (Supplementary Material, lines 543–554):
  - Lemma : `paretoTailMeasure`, `paretoTailMeasure_Ioi`,
    `paretoTailMeasure_Ioc`, `vagueTendsto_paretoTailMeasure_iff_isRVPos`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2604_04118

/-! ### 1. Pareto Tail Measure on `(0, ∞)` -/

section ParetoTailMeasure

/-- The canonical Pareto tail measure `ν_α(A) = ∫_{A ∩ (0, ∞)} α t^{-α - 1} dt` on `ℝ`,
supported on `(0, ∞)`. -/
noncomputable def paretoTailMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (α * t ^ (-α - 1))

theorem paretoTailMeasure_apply (α : ℝ) (A : Set ℝ) :
    paretoTailMeasure α A = ∫⁻ t in A ∩ Set.Ioi 0, ENNReal.ofReal (α * t ^ (-α - 1)) := by
  rw [paretoTailMeasure, withDensity_apply' _ A, (Measure.restrict_comm measurableSet_Ioi).symm,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm]

@[simp] theorem paretoTailMeasure_singleton (α x : ℝ) : paretoTailMeasure α {x} = 0 := by
  rw [paretoTailMeasure_apply]
  exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left Real.volume_singleton)

theorem paretoTailMeasure_eq_inter_Ioi (α : ℝ) (S : Set ℝ) :
    paretoTailMeasure α S = paretoTailMeasure α {t : ℝ | 0 < t ∧ t ∈ S} := by
  rw [paretoTailMeasure_apply, paretoTailMeasure_apply,
    show S ∩ Set.Ioi 0 = {t : ℝ | 0 < t ∧ t ∈ S} ∩ Set.Ioi 0 by ext t; simp [and_comm]]

theorem paretoTailMeasure_Ioi {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    paretoTailMeasure α (Set.Ioi a) = ENNReal.ofReal (a ^ (-α)) := by
  rw [paretoTailMeasure_apply, inter_eq_left.mpr (Set.Ioi_subset_Ioi ha.le)]
  have hint : IntegrableOn (fun t : ℝ ↦ α * t ^ (-α - 1)) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha).const_mul α
  have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi a))] fun t : ℝ ↦ α * t ^ (-α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hα.le (Real.rpow_nonneg (ha.trans ht).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) ha]
  have hne : α ≠ 0 := hα.ne'
  have hexp : -α - 1 + 1 = -α := by ring
  rw [hexp]
  congr 1
  field_simp [hne]

theorem paretoTailMeasure_Ici {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    paretoTailMeasure α (Set.Ici a) = ENNReal.ofReal (a ^ (-α)) := by
  rw [← Set.Ioi_union_left, measure_union (by simp) (measurableSet_singleton a),
    paretoTailMeasure_Ioi hα ha, paretoTailMeasure_singleton, add_zero]

theorem paretoTailMeasure_Ioc {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) :
    paretoTailMeasure α (Set.Ioc a b) = ENNReal.ofReal (a ^ (-α) - b ^ (-α)) := by
  have hb : 0 < b := ha.trans_le hab
  have hunion : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
  have hmeas : paretoTailMeasure α (Set.Ioi a) =
      paretoTailMeasure α (Set.Ioc a b) + paretoTailMeasure α (Set.Ioi b) := by
    rw [hunion, measure_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
  rw [paretoTailMeasure_Ioi hα ha, paretoTailMeasure_Ioi hα hb] at hmeas
  have hle : b ^ (-α) ≤ a ^ (-α) := Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
  rw [ENNReal.ofReal_sub _ (Real.rpow_nonneg hb.le _)]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hmeas.symm

theorem paretoTailMeasure_Ioo {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) :
    paretoTailMeasure α (Set.Ioo a b) = ENNReal.ofReal (a ^ (-α) - b ^ (-α)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have h := paretoTailMeasure_Ioc hα ha hab
    rw [← Set.Ioo_union_right hlt, measure_union (by simp) (measurableSet_singleton b),
      paretoTailMeasure_singleton, add_zero] at h
    exact h

theorem paretoTailMeasure_Icc {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) :
    paretoTailMeasure α (Set.Icc a b) = ENNReal.ofReal (a ^ (-α) - b ^ (-α)) := by
  rw [← Set.Ioc_union_left hab, measure_union (by simp) (measurableSet_singleton a),
    paretoTailMeasure_Ioc hα ha hab, paretoTailMeasure_singleton, add_zero]

theorem paretoTailMeasure_Ico {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) :
    paretoTailMeasure α (Set.Ico a b) = ENNReal.ofReal (a ^ (-α) - b ^ (-α)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [← Set.Ioo_union_left hlt, measure_union (by simp) (measurableSet_singleton a),
      paretoTailMeasure_Ioo hα ha hab, paretoTailMeasure_singleton, add_zero]

theorem paretoTailMeasure_real_Ioi {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    (paretoTailMeasure α).real (Set.Ioi a) = a ^ (-α) := by
  rw [Measure.real, paretoTailMeasure_Ioi hα ha, ENNReal.toReal_ofReal (Real.rpow_nonneg ha.le _)]

theorem paretoTailMeasure_real_Ioc {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a ≤ b) :
    (paretoTailMeasure α).real (Set.Ioc a b) = a ^ (-α) - b ^ (-α) := by
  have hb : 0 < b := ha.trans_le hab
  have hle : b ^ (-α) ≤ a ^ (-α) := Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
  rw [Measure.real, paretoTailMeasure_Ioc hα ha hab, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

theorem paretoTailMeasure_lt_top_of_subset_Ici {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {A : Set ℝ} (hA : A ⊆ Set.Ici r) : paretoTailMeasure α A < ⊤ :=
  (measure_mono hA).trans_lt (by rw [paretoTailMeasure_Ici hα hr]; exact ENNReal.ofReal_lt_top)

end ParetoTailMeasure

/-! ### 2. Univariate Tail Ratio Limits and Lemma  -/

section UnivariateRV

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_of_ub_of_lb {f : ℝ → ℝ} {L : ℝ}
    (hub : ∀ ε > 0, ∃ g : ℝ → ℝ, ∃ L_hi : ℝ, L_hi ≤ L + ε ∧
      Tendsto g atTop (𝓝 L_hi) ∧ ∀ᶠ x in atTop, f x ≤ g x)
    (hlb : ∀ ε > 0, ∃ h : ℝ → ℝ, ∃ L_lo : ℝ, L - ε ≤ L_lo ∧
      Tendsto h atTop (𝓝 L_lo) ∧ ∀ᶠ x in atTop, h x ≤ f x) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, L_hi, hL_hi, hg, hfg⟩ := hub (ε / 2) (half_pos hε)
  obtain ⟨h, L_lo, hL_lo, hh, hhf⟩ := hlb (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hh (ε / 2) (half_pos hε)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hfg
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp hhf
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun x hx ↦ ?_⟩
  have hx1 : N₁ ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hx
  have hx2 : N₂ ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hx
  have hx3 : N₃ ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hx4 : N₄ ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  have h1 : g x - L_hi < ε / 2 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN₁ x hx1)
  have h2 : L_lo - h x < ε / 2 := by
    have := hN₂ x hx2
    rw [Real.dist_eq, abs_sub_comm] at this
    exact (le_abs_self _).trans_lt this
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hN₃ x hx3, hN₄ x hx4]

private lemma image_mul_left_eq_preimage {x : ℝ} (hx : 0 < x) (A : Set ℝ) :
    (fun t ↦ x * t) '' A = {y | x⁻¹ * y ∈ A} := by
  ext y
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [inv_mul_cancel_left₀ hx.ne']
  · intro hy
    exact ⟨x⁻¹ * y, hy, mul_inv_cancel_left₀ hx.ne' y⟩

private lemma connected_inter_frontier_nonempty {I A : Set ℝ} (hI : IsConnected I)
    (h1 : (I ∩ closure A).Nonempty) (h2 : (I ∩ closure Aᶜ).Nonempty) :
    (I ∩ frontier A).Nonempty := by
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hsub : I ⊆ (closure A)ᶜ ∪ (closure Aᶜ)ᶜ := by
    intro x hx
    by_contra hmem
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hmem
    have hfront : x ∈ frontier A := by
      rw [frontier_eq_closure_inter_closure]
      exact hmem
    have : x ∈ I ∩ frontier A := ⟨hx, hfront⟩
    rw [hdisj] at this
    exact this
  have hdisj_open : I ∩ ((closure A)ᶜ ∩ (closure Aᶜ)ᶜ) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
    rintro ⟨_, hx1, hx2⟩
    by_cases hxA : x ∈ A
    · exact hx1 (subset_closure hxA)
    · exact hx2 (subset_closure hxA)
  rcases isPreconnected_iff_subset_of_disjoint.mp hI.2 (closure A)ᶜ (closure Aᶜ)ᶜ
    isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hsub hdisj_open with hsub1 | hsub2
  · obtain ⟨x, hxI, hxA⟩ := h1
    exact hsub1 hxI hxA
  · obtain ⟨x, hxI, hxAc⟩ := h2
    exact hsub2 hxI hxAc

theorem IsRVPos.eventually_tail_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {α : ℝ} (hX : IsRVPos μ X α) :
    ∀ᶠ x in atTop, 0 < μ.real {ω | x < X ω} :=
  hX.isRegularlyVarying.eventually_pos

theorem IsRVPos.tendsto_tail_Ioi_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {α : ℝ} (hX : IsRVPos μ X α) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ μ.real {ω | c * x < X ω} / μ.real {ω | x < X ω}) atTop (𝓝 (c ^ (-α))) :=
  hX.isRegularlyVarying.tendsto_div hc

theorem IsRVPos.tendsto_tail_Ioc_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {α : ℝ} (hX : IsRVPos μ X α) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x ↦ μ.real {ω | X ω ∈ Set.Ioc (a * x) (b * x)} / μ.real {ω | x < X ω})
      atTop (𝓝 (a ^ (-α) - b ^ (-α))) := by
  have hb : 0 < b := ha.trans_le hab
  have hpos_a : ∀ᶠ x in atTop, 0 < μ.real {ω | a * x < X ω} :=
    (tendsto_id.const_mul_atTop ha).eventually hX.eventually_tail_pos
  have hev : (fun x ↦ μ.real {ω | X ω ∈ Set.Ioc (a * x) (b * x)} / μ.real {ω | x < X ω}) =ᶠ[atTop]
      fun x ↦ μ.real {ω | a * x < X ω} / μ.real {ω | x < X ω} -
        μ.real {ω | b * x < X ω} / μ.real {ω | x < X ω} := by
    filter_upwards [eventually_gt_atTop 0, hpos_a] with x hx hpa
    have hne_top : μ {ω | a * x < X ω} ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hpa).2.ne
    have hsub : {ω | b * x < X ω} ⊆ {ω | a * x < X ω} := fun ω hω ↦
      (mul_le_mul_of_nonneg_right hab hx.le).trans_lt hω
    have hdiff : {ω | X ω ∈ Set.Ioc (a * x) (b * x)} =
        {ω | a * x < X ω} \ {ω | b * x < X ω} := by
      ext ω; simp [Set.mem_Ioc, not_lt]
    rw [hdiff, measureReal_sdiff (μ := μ) hsub
      (measurableSet_lt measurable_const hX.measurable), sub_div]
  exact ((hX.tendsto_tail_Ioi_div ha).sub (hX.tendsto_tail_Ioi_div hb)).congr' hev.symm

theorem IsRVPos.tendsto_tail_singleton_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {α : ℝ} (hX : IsRVPos μ X α) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ μ.real {ω | X ω = c * x} / μ.real {ω | x < X ω}) atTop (𝓝 0) := by
  refine tendsto_of_ub_of_lb ?_ ?_
  · intro ε hε
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_rpow_const c (-α) (Or.inl hc.ne')) ε hε
    set δ := min (c / 2) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hc) (half_pos hδ₀)
    have ha_pos : 0 < c - δ := by have : δ ≤ c / 2 := min_le_left _ _; linarith
    have hdist_lt : dist (c - δ) c < δ₀ := by
      rw [Real.dist_eq, show c - δ - c = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₀)
    have hdiff_le : (c - δ) ^ (-α) - c ^ (-α) ≤ 0 + ε := by
      have := hball hdist_lt
      rw [Real.dist_eq] at this
      linarith [(le_abs_self _).trans_lt this]
    refine ⟨fun x ↦ μ.real {ω | X ω ∈ Set.Ioc ((c - δ) * x) (c * x)} / μ.real {ω | x < X ω},
      (c - δ) ^ (-α) - c ^ (-α), hdiff_le, hX.tendsto_tail_Ioc_div ha_pos (by linarith), ?_⟩
    have hpos_a : ∀ᶠ x in atTop, 0 < μ.real {ω | (c - δ) * x < X ω} :=
      (tendsto_id.const_mul_atTop ha_pos).eventually hX.eventually_tail_pos
    filter_upwards [eventually_gt_atTop 0, hpos_a] with x hx hpa
    have hne_top : μ {ω | (c - δ) * x < X ω} ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hpa).2.ne
    have hsub : {ω | X ω = c * x} ⊆ {ω | X ω ∈ Set.Ioc ((c - δ) * x) (c * x)} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω
      exact ⟨hω ▸ mul_lt_mul_of_pos_right (by linarith) hx, le_of_eq hω⟩
    have hfin_ab : μ {ω | X ω ∈ Set.Ioc ((c - δ) * x) (c * x)} ≠ ⊤ :=
      ne_top_of_le_ne_top hne_top (measure_mono fun ω hω ↦ hω.1)
    exact div_le_div_of_nonneg_right (measureReal_mono hsub) measureReal_nonneg
  · intro ε hε
    exact ⟨fun _ ↦ 0, 0, by linarith, tendsto_const_nhds,
      Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg⟩

private lemma IsRVPos.tendsto_tail_Icc_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {α : ℝ} (hX : IsRVPos μ X α) {A : Set ℝ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hA : A ⊆ Set.Icc r R)
    (hfront : paretoTailMeasure α (frontier A ∩ Set.Ioi 0) = 0) :
    Tendsto (fun x ↦ μ.real {ω | X ω ∈ (fun t ↦ x * t) '' A} / μ.real {ω | x < X ω})
      atTop (𝓝 ((paretoTailMeasure α).real A)) := by
  classical
  have hα : 0 < α := hX.alpha_pos
  let F : Set ℝ := frontier A ∩ Set.Icc r R
  have hF_closed : IsClosed F := isClosed_frontier.inter isClosed_Icc
  have hF_sub : F ⊆ Set.Ici (r / 2) := fun t ht ↦ by
    have : r ≤ t := ht.2.1; simp only [mem_Ici]; linarith
  have hF_meas : paretoTailMeasure α F = 0 :=
    measure_mono_null (fun t ht ↦ And.intro ht.1 (hr.trans_le ht.2.1)) hfront
  let seq : ℕ → Set ℝ := fun n ↦ Metric.thickening (1 / (n + 1 : ℝ)) F ∩ Set.Ici (r / 2)
  have hthick_tendsto : Tendsto (fun n : ℕ ↦ (paretoTailMeasure α).real (seq n)) atTop (𝓝 0) := by
    have h0 : (paretoTailMeasure α).real F = 0 := by simp [Measure.real, hF_meas]
    rw [← h0]
    have hanti : Antitone seq := fun m n hmn ↦ inter_subset_inter_left _
      (Metric.thickening_mono (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) F)
    have hfin : paretoTailMeasure α (seq 0) ≠ ⊤ :=
      (paretoTailMeasure_lt_top_of_subset_Ici hα (half_pos hr) inter_subset_right).ne
    have hinter : (⋂ n : ℕ, seq n) = F := by
      ext y
      simp only [mem_iInter, seq, mem_inter_iff, Metric.mem_thickening_iff]
      constructor
      · intro hy
        have hinf : Metric.infDist y F = 0 := by
          refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          obtain ⟨w, hwF, hdist⟩ := (hy n).1
          calc Metric.infDist y F ≤ dist y w := Metric.infDist_le_dist_of_mem hwF
            _ ≤ 1 / (n + 1 : ℝ) := hdist.le
            _ ≤ 0 + ε := by linarith
        by_cases hFne : F.Nonempty
        · exact (hF_closed.mem_iff_infDist_zero hFne).mpr hinf
        · rw [not_nonempty_iff_eq_empty] at hFne
          obtain ⟨w, hwF, _⟩ := (hy 0).1; rw [hFne] at hwF; exact hwF.elim
      · intro hyF n
        exact ⟨⟨y, hyF, by rw [dist_self]; positivity⟩, hF_sub hyF⟩
    have ht := tendsto_measure_iInter_atTop (fun n ↦ (Metric.isOpen_thickening.measurableSet.inter
      measurableSet_Ici).nullMeasurableSet) hanti ⟨0, hfin⟩
    rw [hinter] at ht
    exact (ENNReal.tendsto_toReal (hF_meas ▸ ENNReal.zero_ne_top)).comp ht
  have hgrid : ∀ ε > 0, ∃ (N : ℕ) (S_in S_out : Finset ℕ),
      0 < N ∧ S_in ⊆ Finset.range N ∧ S_out ⊆ Finset.range N ∧ S_in ⊆ S_out ∧
      (let step := (R - r) / N
       let pt := fun k : ℕ ↦ r + k * step
       (⋃ k ∈ S_in, Set.Ioc (pt k) (pt (k + 1))) ⊆ A ∧
       A ⊆ {r} ∪ ⋃ k ∈ S_out, Set.Ioc (pt k) (pt (k + 1)) ∧
       ∑ k ∈ S_out, (paretoTailMeasure α).real (Set.Ioc (pt k) (pt (k + 1))) -
         ∑ k ∈ S_in, (paretoTailMeasure α).real (Set.Ioc (pt k) (pt (k + 1))) ≤ ε) := by
    intro ε hε
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hthick_tendsto ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((R - r) * (m + 1 : ℝ))
    set N := max M₀ 1
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    set step := (R - r) / N
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr hrR) hN_real
    have hstep_lt : step < 1 / (m + 1 : ℝ) := by
      rw [div_lt_div_iff₀ hN_real (by positivity), one_mul]
      exact hM₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    let pt : ℕ → ℝ := fun k ↦ r + k * step
    have hpt_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → pt k₁ ≤ pt k₂ := fun k₁ k₂ hle ↦ by dsimp [pt]; gcongr
    have hpt_lt_succ : ∀ k : ℕ, pt k < pt (k + 1) := fun k ↦ by dsimp [pt]; push_cast; linarith
    have hpt_zero : pt 0 = r := by simp [pt]
    have hpt_N : pt N = R := by dsimp [pt, step]; rw [mul_div_cancel₀ _ hN_real.ne']; ring
    let S_in := (Finset.range N).filter fun k ↦ Set.Ioc (pt k) (pt (k + 1)) ⊆ interior A
    let S_out := (Finset.range N).filter fun k ↦ (Set.Ioc (pt k) (pt (k + 1)) ∩ closure A).Nonempty
    have h_in_out : S_in ⊆ S_out := fun k hk ↦ by
      simp only [S_in, S_out, Finset.mem_filter] at hk ⊢
      obtain ⟨z, hz⟩ := nonempty_Ioc.mpr (hpt_lt_succ k)
      exact ⟨hk.1, z, hz, subset_closure (interior_subset (hk.2 hz))⟩
    refine ⟨N, S_in, S_out, hN_pos, Finset.filter_subset _ _, Finset.filter_subset _ _, h_in_out,
      ?_, ?_, ?_⟩
    · intro y hy
      simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨k, hk, hyk⟩ := hy
      simp only [S_in, Finset.mem_filter] at hk
      exact interior_subset (hk.2 hyk)
    · intro y hy
      have hy_cc := hA hy
      rcases eq_or_lt_of_le hy_cc.1 with rfl | hgt
      · exact Or.inl rfl
      · right
        have hex : ∀ n ≤ N, y ≤ pt n → ∃ k < n, y ∈ Set.Ioc (pt k) (pt (k + 1)) := by
          intro n; induction n with
          | zero => intro _ hle0; linarith [hpt_zero]
          | succ n ih =>
            intro hn hle_succ
            by_cases hle_n : y ≤ pt n
            · obtain ⟨k, hkn, hyk⟩ := ih (Nat.le_of_succ_le hn) hle_n
              exact ⟨k, Nat.lt_succ_of_lt hkn, hyk⟩
            · exact ⟨n, Nat.lt_succ_self n, not_le.mp hle_n, hle_succ⟩
        obtain ⟨k, hkN, hyk⟩ := hex N le_rfl (hpt_N ▸ hy_cc.2)
        simp only [mem_iUnion, exists_prop]
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, y, hyk, subset_closure hy⟩, hyk⟩
    · rw [← Finset.sum_sdiff h_in_out, add_sub_cancel_right]
      have hdisj : PairwiseDisjoint (S_out \ S_in : Set ℕ) fun k ↦ Set.Ioc (pt k) (pt (k + 1)) := by
        intro k₁ _ k₂ _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Set.Ioc_disjoint_Ioc_of_le (hpt_mono _ _ (Nat.succ_le_of_lt hlt))
        · exact (Set.Ioc_disjoint_Ioc_of_le (hpt_mono _ _ (Nat.succ_le_of_lt hgt))).symm
      have hunion_sub : (⋃ k ∈ S_out \ S_in, Set.Ioc (pt k) (pt (k + 1))) ⊆ seq m := by
        intro y hy
        simp only [mem_iUnion, exists_prop, Finset.mem_sdiff] at hy
        obtain ⟨k, ⟨hk_out, hk_not_in⟩, hyk⟩ := hy
        simp only [S_out, Finset.mem_filter, Finset.mem_range] at hk_out
        simp only [S_in, Finset.mem_filter, Finset.mem_range, not_and] at hk_not_in
        obtain ⟨z, hz_ioc, hz_not_int⟩ := not_subset.mp (hk_not_in hk_out.1)
        obtain ⟨u, hu_ioc, hu_cl⟩ := hk_out.2
        obtain ⟨w, hwJ, hw_front⟩ := connected_inter_frontier_nonempty
          (isConnected_Icc (hpt_lt_succ k).le)
          ⟨u, Set.Ioc_subset_Icc_self (a := pt k) (b := pt (k + 1)) hu_ioc, hu_cl⟩
          ⟨z, Set.Ioc_subset_Icc_self (a := pt k) (b := pt (k + 1)) hz_ioc, by rwa [closure_compl]⟩
        have hwF : w ∈ F := ⟨hw_front,
          (hpt_zero ▸ hpt_mono 0 k (Nat.zero_le k)).trans hwJ.1,
          hwJ.2.trans ((hpt_mono (k + 1) N (Nat.succ_le_of_lt hk_out.1)).trans hpt_N.le)⟩
        refine ⟨Metric.mem_thickening_iff.mpr ⟨w, hwF, ?_⟩, ?_⟩
        · rw [Real.dist_eq, abs_lt]
          have hlen : pt (k + 1) - pt k = step := by dsimp [pt]; push_cast; ring
          constructor <;> linarith [hyk.1, hyk.2, hwJ.1, hwJ.2]
        · have hyr : r ≤ y := (hpt_zero ▸ hpt_mono 0 k (Nat.zero_le k)).trans hyk.1.le
          simp only [mem_Ici]; linarith
      have hfin_seq : paretoTailMeasure α (seq m) ≠ ⊤ :=
        (paretoTailMeasure_lt_top_of_subset_Ici hα (half_pos hr) inter_subset_right).ne
      have hfin_union : paretoTailMeasure α (⋃ k ∈ S_out \ S_in, Set.Ioc (pt k) (pt (k + 1))) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin_seq (measure_mono hunion_sub)
      have hdisj' : PairwiseDisjoint ((S_out \ S_in : Finset ℕ) : Set ℕ)
          fun k ↦ Set.Ioc (pt k) (pt (k + 1)) := by
        rw [Finset.coe_sdiff]
        exact hdisj
      rw [← measureReal_biUnion_finset hdisj' (fun _ _ ↦ measurableSet_Ioc)
        (fun k hk ↦ ne_top_of_le_ne_top hfin_union
          (measure_mono (subset_biUnion_of_mem (u := fun k ↦ Set.Ioc (pt k) (pt (k + 1))) hk)))]
      have hm_le : |(paretoTailMeasure α).real (seq m)| < ε := by
        simpa [Real.dist_eq] using hm m le_rfl
      calc (paretoTailMeasure α).real (⋃ k ∈ S_out \ S_in, Set.Ioc (pt k) (pt (k + 1)))
          ≤ (paretoTailMeasure α).real (seq m) := measureReal_mono hunion_sub
        _ ≤ ε := (le_abs_self _).trans hm_le.le
  have hfin_A : paretoTailMeasure α A ≠ ⊤ :=
    (paretoTailMeasure_lt_top_of_subset_Ici hα hr (hA.trans Set.Icc_subset_Ici_self)).ne
  have hpos_r2 : ∀ᶠ x in atTop, 0 < μ.real {ω | (r / 2) * x < X ω} :=
    (tendsto_id.const_mul_atTop (half_pos hr)).eventually hX.eventually_tail_pos
  refine tendsto_of_ub_of_lb ?_ ?_
  · intro ε hε
    obtain ⟨N, S_in, S_out, hN_pos, _, _, h_in_out, hsub_in, hsub_out, hdiff_le⟩ := hgrid ε hε
    let step := (R - r) / N
    let pt := fun k : ℕ ↦ r + k * step
    have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hrR.le) (Nat.cast_nonneg N)
    have hpt_pos : ∀ k : ℕ, 0 < pt k := fun k ↦ by
      have : 0 ≤ (k : ℝ) * step := mul_nonneg (Nat.cast_nonneg k) hstep_nn; dsimp [pt]; linarith
    have hpt_le : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k ↦ by dsimp [pt]; push_cast; linarith
    have hlim_out : Tendsto (fun x ↦ μ.real {ω | X ω = r * x} / μ.real {ω | x < X ω} +
        ∑ k ∈ S_out, μ.real {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)} / μ.real {ω | x < X ω})
        atTop (𝓝 (0 + ∑ k ∈ S_out, (paretoTailMeasure α).real (Set.Ioc (pt k) (pt (k + 1))))) := by
      refine (hX.tendsto_tail_singleton_div hr).add (tendsto_finset_sum_atTop S_out fun k _ ↦ ?_)
      rw [paretoTailMeasure_real_Ioc hα (hpt_pos k) (hpt_le k)]
      exact hX.tendsto_tail_Ioc_div (hpt_pos k) (hpt_le k)
    have hlim_le : 0 + ∑ k ∈ S_out, (paretoTailMeasure α).real (Set.Ioc (pt k) (pt (k + 1))) ≤
        (paretoTailMeasure α).real A + ε := by
      have hdisj_in : PairwiseDisjoint (S_in : Set ℕ) fun k ↦ Set.Ioc (pt k) (pt (k + 1)) := by
        intro k₁ _ k₂ _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Set.Ioc_disjoint_Ioc_of_le (by dsimp [pt]; gcongr; exact Nat.succ_le_of_lt hlt)
        · exact (Set.Ioc_disjoint_Ioc_of_le
            (by dsimp [pt]; gcongr; exact Nat.succ_le_of_lt hgt)).symm
      have hsum_in_le : ∑ k ∈ S_in, (paretoTailMeasure α).real (Set.Ioc (pt k) (pt (k + 1))) ≤
          (paretoTailMeasure α).real A := by
        rw [← measureReal_biUnion_finset hdisj_in (fun _ _ ↦ measurableSet_Ioc)
          (fun k hk ↦ ne_top_of_le_ne_top hfin_A
            (measure_mono ((subset_iUnion₂ k hk).trans hsub_in)))]
        exact measureReal_mono hsub_in
      linarith
    refine ⟨_, _, hlim_le, hlim_out, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hpos_r2] with x hx hpr2
    have hne_top_r2 : μ {ω | (r / 2) * x < X ω} ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hpr2).2.ne
    have hcov : {ω | X ω ∈ (fun t ↦ x * t) '' A} ⊆
        {ω | X ω = r * x} ∪ ⋃ k ∈ S_out, {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)} := by
      intro ω hω
      rw [image_mul_left_eq_preimage hx] at hω
      rcases hsub_out hω with h_eq | h_u
      · left
        exact (mul_inv_cancel_left₀ hx.ne' (X ω)).symm.trans
          (by rw [show x⁻¹ * X ω = r from h_eq, mul_comm])
      · right
        simp only [mem_iUnion, exists_prop] at h_u ⊢
        obtain ⟨k, hk, hyk⟩ := h_u
        refine ⟨k, hk, ?_, ?_⟩
        · have := mul_lt_mul_of_pos_left hyk.1 hx
          rwa [mul_inv_cancel_left₀ hx.ne', mul_comm x] at this
        · have := mul_le_mul_of_nonneg_left hyk.2 hx.le
          rwa [mul_inv_cancel_left₀ hx.ne', mul_comm x] at this
    have hfin_u : ∀ k ∈ S_out, μ {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)} ≠ ⊤ := fun k _ ↦
      ne_top_of_le_ne_top hne_top_r2 (measure_mono fun ω hω ↦
        (mul_lt_mul_of_pos_right
          (by
            have : 0 ≤ (k : ℝ) * step := mul_nonneg (Nat.cast_nonneg k) hstep_nn
            dsimp [pt]; linarith) hx).trans hω.1)
    have hfin_bi : μ (⋃ k ∈ S_out, {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)}) ≠ ⊤ :=
      (measure_biUnion_lt_top S_out.finite_toSet fun k hk ↦ (hfin_u k hk).lt_top).ne
    have hfin_r : μ {ω | X ω = r * x} ≠ ⊤ :=
      ne_top_of_le_ne_top hne_top_r2 (measure_mono fun ω (hω : X ω = r * x) ↦ by
        simp only [mem_ofPred_eq, hω]; exact mul_lt_mul_of_pos_right (half_lt_self hr) hx)
    have hfin_rhs : μ ({ω | X ω = r * x} ∪
        ⋃ k ∈ S_out, {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)}) ≠ ⊤ :=
      measure_union_ne_top hfin_r hfin_bi
    have hmeas_union : μ.real {ω | X ω ∈ (fun t ↦ x * t) '' A} ≤
        μ.real {ω | X ω = r * x} +
          ∑ k ∈ S_out, μ.real {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)} := by
      calc μ.real {ω | X ω ∈ (fun t ↦ x * t) '' A}
          ≤ μ.real ({ω | X ω = r * x} ∪
              ⋃ k ∈ S_out, {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)}) :=
            measureReal_mono hcov
        _ ≤ μ.real {ω | X ω = r * x} +
              μ.real (⋃ k ∈ S_out, {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)}) :=
            measureReal_union_le _ _
        _ ≤ μ.real {ω | X ω = r * x} +
              ∑ k ∈ S_out, μ.real {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)} := by
            gcongr; exact measureReal_biUnion_finset_le S_out _
    rw [← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right hmeas_union measureReal_nonneg
  · intro ε hε
    obtain ⟨N, S_in, S_out, hN_pos, _, _, _, hsub_in, hsub_out, hdiff_le⟩ := hgrid ε hε
    let step := (R - r) / N
    let pt := fun k : ℕ ↦ r + k * step
    have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hrR.le) (Nat.cast_nonneg N)
    have hpt_pos : ∀ k : ℕ, 0 < pt k := fun k ↦ by
      have : 0 ≤ (k : ℝ) * step := mul_nonneg (Nat.cast_nonneg k) hstep_nn; dsimp [pt]; linarith
    have hpt_le : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k ↦ by dsimp [pt]; push_cast; linarith
    have hlim_in : Tendsto
        (fun x ↦ ∑ k ∈ S_in,
          μ.real {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)} / μ.real {ω | x < X ω})
        atTop (𝓝 (∑ k ∈ S_in, (paretoTailMeasure α).real (Set.Ioc (pt k) (pt (k + 1))))) := by
      refine tendsto_finset_sum_atTop S_in fun k _ ↦ ?_
      rw [paretoTailMeasure_real_Ioc hα (hpt_pos k) (hpt_le k)]
      exact hX.tendsto_tail_Ioc_div (hpt_pos k) (hpt_le k)
    have hlim_ge : (paretoTailMeasure α).real A - ε ≤
        ∑ k ∈ S_in, (paretoTailMeasure α).real (Set.Ioc (pt k) (pt (k + 1))) := by
      have hdisj_out : PairwiseDisjoint (S_out : Set ℕ) fun k ↦ Set.Ioc (pt k) (pt (k + 1)) := by
        intro k₁ _ k₂ _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Set.Ioc_disjoint_Ioc_of_le (by dsimp [pt]; gcongr; exact Nat.succ_le_of_lt hlt)
        · exact (Set.Ioc_disjoint_Ioc_of_le
            (by dsimp [pt]; gcongr; exact Nat.succ_le_of_lt hgt)).symm
      have hunion_fin : paretoTailMeasure α (⋃ k ∈ S_out, Set.Ioc (pt k) (pt (k + 1))) ≠ ⊤ :=
        (paretoTailMeasure_lt_top_of_subset_Ici hα hr fun y hy ↦ by
          simp only [mem_iUnion, exists_prop] at hy
          obtain ⟨k, _, hyk⟩ := hy
          have : 0 ≤ (k : ℝ) * step := mul_nonneg (Nat.cast_nonneg k) hstep_nn
          simp only [mem_Ici]; dsimp [pt] at hyk; linarith [hyk.1]).ne
      have hfin_r_union :
          paretoTailMeasure α ({r} ∪ ⋃ k ∈ S_out, Set.Ioc (pt k) (pt (k + 1))) ≠ ⊤ :=
        measure_union_ne_top (by simp) hunion_fin
      have hA_le_out : (paretoTailMeasure α).real A ≤
          ∑ k ∈ S_out, (paretoTailMeasure α).real (Set.Ioc (pt k) (pt (k + 1))) := by
        calc (paretoTailMeasure α).real A
            ≤ (paretoTailMeasure α).real ({r} ∪ ⋃ k ∈ S_out, Set.Ioc (pt k) (pt (k + 1))) :=
              measureReal_mono hsub_out
          _ ≤ (paretoTailMeasure α).real {r} +
                (paretoTailMeasure α).real (⋃ k ∈ S_out, Set.Ioc (pt k) (pt (k + 1))) :=
              measureReal_union_le _ _
          _ = ∑ k ∈ S_out, (paretoTailMeasure α).real (Set.Ioc (pt k) (pt (k + 1))) := by
              rw [measureReal_biUnion_finset hdisj_out (fun _ _ ↦ measurableSet_Ioc)
                (fun k hk ↦ ne_top_of_le_ne_top hunion_fin
                  (measure_mono
                    (subset_biUnion_of_mem (u := fun k ↦ Set.Ioc (pt k) (pt (k + 1))) hk)))]
              simp only [Measure.real, paretoTailMeasure_singleton, ENNReal.toReal_zero, zero_add]
      linarith
    refine ⟨_, _, hlim_ge, hlim_in, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hpos_r2] with x hx hpr2
    have hne_top_r2 : μ {ω | (r / 2) * x < X ω} ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hpr2).2.ne
    have hdisj_x : PairwiseDisjoint (S_in : Set ℕ)
        fun k ↦ {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)} := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro ω h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : pt (k₁ + 1) * x ≤ pt k₂ * x := by
          gcongr; dsimp [pt]; gcongr; exact Nat.succ_le_of_lt hlt
        linarith [h1.2, h2.1]
      · have hle : pt (k₂ + 1) * x ≤ pt k₁ * x := by
          gcongr; dsimp [pt]; gcongr; exact Nat.succ_le_of_lt hgt
        linarith [h2.2, h1.1]
    have hsub_x : (⋃ k ∈ S_in, {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)}) ⊆
        {ω | X ω ∈ (fun t ↦ x * t) '' A} := by
      intro ω hω
      simp only [mem_iUnion, exists_prop] at hω
      obtain ⟨k, hk, hyk⟩ := hω
      rw [image_mul_left_eq_preimage hx]
      exact hsub_in (mem_iUnion₂.mpr ⟨k, hk,
        by rw [lt_inv_mul_iff₀ hx, mul_comm x]; exact hyk.1,
        by rw [inv_mul_le_iff₀ hx, mul_comm x]; exact hyk.2⟩)
    have hfin_A_x : μ {ω | X ω ∈ (fun t ↦ x * t) '' A} ≠ ⊤ :=
      ne_top_of_le_ne_top hne_top_r2 (measure_mono fun ω hω ↦ by
        rw [image_mul_left_eq_preimage hx] at hω
        have hr_le : r ≤ x⁻¹ * X ω := (hA hω).1
        rw [le_inv_mul_iff₀ hx, mul_comm] at hr_le
        simp only [mem_ofPred_eq]; linarith [mul_lt_mul_of_pos_right (half_lt_self hr) hx])
    have hfin_u_x : ∀ k ∈ S_in, μ {ω | X ω ∈ Set.Ioc (pt k * x) (pt (k + 1) * x)} ≠ ⊤ :=
      fun k hk ↦ ne_top_of_le_ne_top hfin_A_x (measure_mono ((subset_iUnion₂ k hk).trans hsub_x))
    rw [← Finset.sum_div, ← measureReal_biUnion_finset hdisj_x
      (fun _ _ ↦ (measurableSet_Ioc.preimage hX.measurable)) hfin_u_x]
    exact div_le_div_of_nonneg_right (measureReal_mono hsub_x) measureReal_nonneg

/-- Lemma  (set vague convergence characterization): a non-negative random
variable `X` is regularly varying with index `α > 0` if and only if the normalized tail measures
`A ↦ ℙ(x^{-1} X ∈ A) / ℙ(X > x)` converge to `ν_α(A)` on every Borel set `A ⊆ [r, ∞)` (`r > 0`)
whose boundary has `ν_α`-measure zero. -/
theorem vagueTendsto_paretoTailMeasure_iff_isRVPos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {α : ℝ} (hα : 0 < α) (hmeas : Measurable X)
    (hnonneg : ∀ ω, 0 ≤ X ω) :
    IsRVPos μ X α ↔
      ∀ (A : Set ℝ) (r : ℝ), 0 < r → A ⊆ Set.Ici r → MeasurableSet A →
        paretoTailMeasure α (frontier A ∩ Set.Ioi 0) = 0 →
        Tendsto (fun x ↦ μ.real {ω | X ω ∈ (fun t ↦ x * t) '' A} / μ.real {ω | x < X ω})
          atTop (𝓝 ((paretoTailMeasure α).real A)) := by
  constructor
  · intro hX A r hr hA _ hfront
    have hfin_A : paretoTailMeasure α A ≠ ⊤ := (paretoTailMeasure_lt_top_of_subset_Ici hα hr hA).ne
    have hpos_r2 : ∀ᶠ x in atTop, 0 < μ.real {ω | (r / 2) * x < X ω} :=
      (tendsto_id.const_mul_atTop (half_pos hr)).eventually hX.eventually_tail_pos
    have htrunc : ∀ ε > 0, ∃ R > r, R ^ (-α) ≤ ε ∧
        Tendsto (fun x ↦ μ.real {ω | X ω ∈ (fun t ↦ x * t) '' (A ∩ Set.Icc r R)} /
          μ.real {ω | x < X ω}) atTop (𝓝 ((paretoTailMeasure α).real (A ∩ Set.Icc r R))) := by
      intro ε hε
      obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp (tendsto_rpow_neg_atTop hα) ε hε
      set R := max (r + 1) (max R₀ 1)
      have hrR : r < R := by linarith [le_max_left (r + 1) (max R₀ 1)]
      have hR_pos : 0 < R := hr.trans hrR
      have hR_pow_le : R ^ (-α) ≤ ε := by
        have h2 : R₀ ≤ R := (le_max_left R₀ 1).trans (le_max_right _ _)
        simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg hR_pos.le _)] using (hR₀ R h2).le
      have hfront_cc : paretoTailMeasure α (frontier (A ∩ Set.Icc r R) ∩ Set.Ioi 0) = 0 := by
        refine measure_mono_null (fun t ht ↦ ?_) (measure_union_null hfront
          (measure_union_null (paretoTailMeasure_singleton α r) (paretoTailMeasure_singleton α R)))
        rcases frontier_inter_subset (s := A) (t := Set.Icc r R) ht.1 with h1 | h2
        · exact Or.inl ⟨h1.1, ht.2⟩
        · rw [frontier_Icc hrR.le] at h2; exact Or.inr h2.2
      exact ⟨R, hrR, hR_pow_le, hX.tendsto_tail_Icc_div hr hrR inter_subset_right hfront_cc⟩
    refine tendsto_of_ub_of_lb ?_ ?_
    · intro ε hε
      obtain ⟨R, hrR, hR_pow_le, hlim_cc⟩ := htrunc ε hε
      have hR_pos : 0 < R := hr.trans hrR
      have hmono_cc : (paretoTailMeasure α).real (A ∩ Set.Icc r R) ≤
          (paretoTailMeasure α).real A :=
        measureReal_mono (inter_subset_left (s := A) (t := Set.Icc r R))
      refine ⟨fun x ↦ μ.real {ω | X ω ∈ (fun t ↦ x * t) '' (A ∩ Set.Icc r R)} /
          μ.real {ω | x < X ω} + μ.real {ω | R * x < X ω} / μ.real {ω | x < X ω},
        (paretoTailMeasure α).real (A ∩ Set.Icc r R) + R ^ (-α),
        by linarith,
        hlim_cc.add (hX.tendsto_tail_Ioi_div hR_pos), ?_⟩
      filter_upwards [eventually_gt_atTop 0, hpos_r2] with x hx hpr2
      have hne_top_r2 : μ {ω | (r / 2) * x < X ω} ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hpr2).2.ne
      have hcov : {ω | X ω ∈ (fun t ↦ x * t) '' A} ⊆
          {ω | X ω ∈ (fun t ↦ x * t) '' (A ∩ Set.Icc r R)} ∪ {ω | R * x < X ω} := by
        intro ω hω
        rw [image_mul_left_eq_preimage hx] at hω ⊢
        by_cases hleR : x⁻¹ * X ω ≤ R
        · exact Or.inl ⟨hω, hA hω, hleR⟩
        · right; push Not at hleR; rwa [lt_inv_mul_iff₀ hx, mul_comm] at hleR
      have hfin_left : μ {ω | X ω ∈ (fun t ↦ x * t) '' (A ∩ Set.Icc r R)} ≠ ⊤ :=
        ne_top_of_le_ne_top hne_top_r2 (measure_mono fun ω hω ↦ by
          rw [image_mul_left_eq_preimage hx] at hω
          have hr_le : r ≤ x⁻¹ * X ω := hω.2.1
          rw [le_inv_mul_iff₀ hx, mul_comm] at hr_le
          simp only [mem_ofPred_eq]; linarith [mul_lt_mul_of_pos_right (half_lt_self hr) hx])
      have hfin_right : μ {ω | R * x < X ω} ≠ ⊤ :=
        ne_top_of_le_ne_top hne_top_r2 (measure_mono fun ω hω ↦
          (mul_lt_mul_of_pos_right (by linarith) hx).trans hω)
      have hfin_lr : μ ({ω | X ω ∈ (fun t ↦ x * t) '' (A ∩ Set.Icc r R)} ∪ {ω | R * x < X ω}) ≠ ⊤ :=
        measure_union_ne_top hfin_left hfin_right
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        ((measureReal_mono hcov).trans (measureReal_union_le _ _)) measureReal_nonneg
    · intro ε hε
      obtain ⟨R, hrR, hR_pow_le, hlim_cc⟩ := htrunc ε hε
      have hR_pos : 0 < R := hr.trans hrR
      refine ⟨fun x ↦ μ.real {ω | X ω ∈ (fun t ↦ x * t) '' (A ∩ Set.Icc r R)} /
          μ.real {ω | x < X ω},
        (paretoTailMeasure α).real (A ∩ Set.Icc r R), ?_, hlim_cc, ?_⟩
      · have hunion_A : A ⊆ (A ∩ Set.Icc r R) ∪ Set.Ioi R := fun t ht ↦
          if hleR : t ≤ R then Or.inl ⟨ht, hA ht, hleR⟩ else Or.inr (not_le.mp hleR)
        have hfin_R : paretoTailMeasure α (Set.Ioi R) ≠ ⊤ := by
          rw [paretoTailMeasure_Ioi hα hR_pos]; exact ENNReal.ofReal_ne_top
        have hfin_u : paretoTailMeasure α ((A ∩ Set.Icc r R) ∪ Set.Ioi R) ≠ ⊤ :=
          measure_union_ne_top (ne_top_of_le_ne_top hfin_A (measure_mono inter_subset_left)) hfin_R
        have hle_sum : (paretoTailMeasure α).real A ≤
            (paretoTailMeasure α).real (A ∩ Set.Icc r R) + (paretoTailMeasure α).real (Set.Ioi R) :=
          (measureReal_mono hunion_A).trans (measureReal_union_le _ _)
        rw [paretoTailMeasure_real_Ioi hα hR_pos] at hle_sum
        linarith
      · filter_upwards [eventually_gt_atTop 0, hpos_r2] with x hx hpr2
        have hne_top_r2 : μ {ω | (r / 2) * x < X ω} ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hpr2).2.ne
        have hfin_A_x : μ {ω | X ω ∈ (fun t ↦ x * t) '' A} ≠ ⊤ :=
          ne_top_of_le_ne_top hne_top_r2 (measure_mono fun ω hω ↦ by
            rw [image_mul_left_eq_preimage hx] at hω
            have hr_le : r ≤ x⁻¹ * X ω := hA hω
            rw [le_inv_mul_iff₀ hx, mul_comm] at hr_le
            simp only [mem_ofPred_eq]; linarith [mul_lt_mul_of_pos_right (half_lt_self hr) hx])
        exact div_le_div_of_nonneg_right
          (measureReal_mono (Set.preimage_mono (Set.image_mono inter_subset_left)))
          measureReal_nonneg
  · intro hvague
    refine IsRVPos.mk hα hmeas hnonneg ⟨?_, ?_⟩
    · have h1 := hvague (Set.Ioi 1) 1 zero_lt_one Set.Ioi_subset_Ici_self measurableSet_Ioi
        (by
          rw [frontier_Ioi]
          exact measure_mono_null inter_subset_left (paretoTailMeasure_singleton α 1))
      rw [paretoTailMeasure_real_Ioi hα zero_lt_one, Real.one_rpow] at h1
      filter_upwards [eventually_gt_atTop 0,
        h1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx hgt
      have himg : {ω | X ω ∈ (fun t ↦ x * t) '' Set.Ioi 1} = {ω | x < X ω} := by
        ext ω; rw [image_mul_left_eq_preimage hx]; simp only [mem_ofPred_eq, mem_Ioi]
        rw [lt_inv_mul_iff₀ hx, mul_one]
      rw [himg] at hgt
      by_contra hle0
      push Not at hle0
      rw [le_antisymm hle0 measureReal_nonneg, div_zero] at hgt
      norm_num at hgt
    · intro c hc
      have hc_lim := hvague (Set.Ioi c) c hc Set.Ioi_subset_Ici_self measurableSet_Ioi
        (by
          rw [frontier_Ioi]
          exact measure_mono_null inter_subset_left (paretoTailMeasure_singleton α c))
      rw [paretoTailMeasure_real_Ioi hα hc] at hc_lim
      refine hc_lim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      congr 2; ext ω; rw [image_mul_left_eq_preimage hx]; simp only [mem_ofPred_eq, mem_Ioi]
      rw [lt_inv_mul_iff₀ hx, mul_comm]

end UnivariateRV

end Papers.arxiv_2604_04118
