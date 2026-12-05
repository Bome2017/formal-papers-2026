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

public import Papers.arxiv_2604_04118.RegularVariationTail

import Mathlib.Topology.MetricSpace.Thickening

/-!
# Multivariate I.I.D. Regular Variation on Coordinate Axes

Formalization of Lemma  of `main.tex`
(Supplementary Material, lines 562–571), proving that a vector of i.i.d. positive regularly
varying random variables of index `α > 0` vaguely converges under rescaling to the axis-supported
limit measure `ν_ε = ∑_i δ_0 × ⋯ × ν_α × ⋯ × δ_0` on Borel sets separated from the origin.

## Main declarations

- `Papers.arxiv_2604_04118.iidAxisTailMeasure`,
  `Papers.arxiv_2604_04118.iidAxisTailMeasure_apply`,
  `Papers.arxiv_2604_04118.iidAxisTailMeasure_real_eq`: the axis-concentrated limit tail
  measure `ν_ε` on `ℝ^ι`.
- `Papers.arxiv_2604_04118.vagueTendsto_iidAxisTailMeasure`: Lemma
  establishing vague convergence `ℙ(x^{-1} ε ∈ B) / ℙ(ε_{i₀} > x) → ν_ε(B)` for Borel sets `B`
  separated from `0` with `ν_ε(∂B) = 0`.

## Source correspondence

- `main.tex` (Supplementary Material, lines 562–571):
  - Lemma : `iidAxisTailMeasure`, `iidAxisTailMeasure_apply`,
    `iidAxisTailMeasure_real_eq`, `vagueTendsto_iidAxisTailMeasure`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2604_04118

/-! ### Multivariate I.I.D. Regular Variation on Coordinate Axes -/

section MultivariateIIDTail

private lemma tendsto_finset_sum_atTop {ι β : Type*} {l : Filter β} (s : Finset ι)
    {f : ι → β → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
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

/-- The multivariate limit tail measure `ν_ε = ∑_{i ∈ ι} δ_0 × ⋯ × ν_α × ⋯ × δ_0` concentrated
on the coordinate axes of `ℝ^ι`. -/
noncomputable def iidAxisTailMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] (α : ℝ) :
    Measure (ι → ℝ) :=
  ∑ i : ι, (paretoTailMeasure α).map fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t

private lemma measurable_update_zero {ι : Type*} [DecidableEq ι] (i : ι) :
    Measurable fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t :=
  measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact measurable_id
    · simp [hj, measurable_const]

private lemma continuous_update_zero {ι : Type*} [DecidableEq ι] (i : ι) :
    Continuous fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t :=
  continuous_pi fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact continuous_id
    · simp [hj, continuous_const]

private lemma IsIIDSample.measureReal_Ioi_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {noiseLaw : Measure ℝ} {ε : ι → Ω → ℝ}
    (hε : IsIIDSample ε noiseLaw μ) (i j : ι) (c : ℝ) :
    μ.real {ω | c < ε i ω} = μ.real {ω | c < ε j ω} := by
  simp only [Measure.real]
  have h1 : ∀ u : ι, μ {ω | c < ε u ω} = noiseLaw (Set.Ioi c) := fun u ↦ by
    rw [← hε.map_eq u, Measure.map_apply (hε.measurable u) measurableSet_Ioi]; rfl
  rw [h1 i, h1 j]

private noncomputable def axisThickSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Set (ι → ℝ)) (r η : ℝ) (i : ι) : Set ℝ :=
  Set.Ioi (r / 2) ∩ (fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' Metric.thickening η B

private noncomputable def axisInnerSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Set (ι → ℝ)) (r η : ℝ) (i : ι) : Set ℝ :=
  Set.Ioi (r / 2) ∩ (fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' (Metric.thickening η Bᶜ)ᶜ

private noncomputable def axisClosureSlice {ι : Type*} [DecidableEq ι]
    (B : Set (ι → ℝ)) (r : ℝ) (i : ι) : Set ℝ :=
  Set.Ioi (r / 2) ∩ (fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' closure B

private noncomputable def axisInteriorSlice {ι : Type*} [DecidableEq ι]
    (B : Set (ι → ℝ)) (r : ℝ) (i : ι) : Set ℝ :=
  Set.Ioi (r / 2) ∩ (fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' interior B

private lemma axisThickSlice_subset_Ici {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Set (ι → ℝ)) (r η : ℝ) (i : ι) : axisThickSlice B r η i ⊆ Set.Ici (r / 2) :=
  fun _ ht ↦ ht.1.le

private lemma axisInnerSlice_subset_Ici {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Set (ι → ℝ)) (r η : ℝ) (i : ι) : axisInnerSlice B r η i ⊆ Set.Ici (r / 2) :=
  fun _ ht ↦ ht.1.le

private lemma axisClosureSlice_subset_Ici {ι : Type*} [DecidableEq ι]
    (B : Set (ι → ℝ)) (r : ℝ) (i : ι) : axisClosureSlice B r i ⊆ Set.Ici (r / 2) :=
  fun _ ht ↦ ht.1.le

private lemma axisInteriorSlice_subset_Ici {ι : Type*} [DecidableEq ι]
    (B : Set (ι → ℝ)) (r : ℝ) (i : ι) : axisInteriorSlice B r i ⊆ Set.Ici (r / 2) :=
  fun _ ht ↦ ht.1.le

private lemma measurableSet_axisThickSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Set (ι → ℝ)) (r η : ℝ) (i : ι) : MeasurableSet (axisThickSlice B r η i) :=
  measurableSet_Ioi.inter
    (Metric.isOpen_thickening.measurableSet.preimage (measurable_update_zero i))

private lemma measurableSet_axisInnerSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Set (ι → ℝ)) (r η : ℝ) (i : ι) : MeasurableSet (axisInnerSlice B r η i) :=
  measurableSet_Ioi.inter
    ((Metric.isOpen_thickening.measurableSet.compl).preimage (measurable_update_zero i))

private lemma paretoTailMeasure_frontier_axisThickSlice_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α r η : ℝ} {B : Set (ι → ℝ)} {i : ι}
    (hgood : paretoTailMeasure α ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹'
      frontier (Metric.thickening η B) ∩ Set.Ici (r / 2)) = 0) :
    paretoTailMeasure α (frontier (axisThickSlice B r η i) ∩ Set.Ioi 0) = 0 := by
  refine measure_mono_null (fun t ht ↦ ?_)
    (measure_union_null (paretoTailMeasure_singleton α (r / 2)) hgood)
  rcases frontier_inter_subset (s := Set.Ioi (r / 2))
    (t := (fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' Metric.thickening η B) ht.1 with h | h
  · left
    have h1 := h.1
    rwa [frontier_Ioi] at h1
  · right
    exact ⟨(continuous_update_zero i).frontier_preimage_subset (Metric.thickening η B) h.2,
      (isClosed_Ici.closure_subset_iff.mpr (axisThickSlice_subset_Ici B r η i)) ht.1.1⟩

private lemma paretoTailMeasure_frontier_axisInnerSlice_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {α r η : ℝ} {B : Set (ι → ℝ)} {i : ι}
    (hgood : paretoTailMeasure α ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹'
      frontier (Metric.thickening η Bᶜ) ∩ Set.Ici (r / 2)) = 0) :
    paretoTailMeasure α (frontier (axisInnerSlice B r η i) ∩ Set.Ioi 0) = 0 := by
  refine measure_mono_null (fun t ht ↦ ?_)
    (measure_union_null (paretoTailMeasure_singleton α (r / 2)) hgood)
  rcases frontier_inter_subset (s := Set.Ioi (r / 2))
    (t := (fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' (Metric.thickening η Bᶜ)ᶜ) ht.1 with
    h | h
  · left
    have h1 := h.1
    rwa [frontier_Ioi] at h1
  · right
    have h2 := h.2
    rw [preimage_compl, frontier_compl] at h2
    exact ⟨(continuous_update_zero i).frontier_preimage_subset (Metric.thickening η Bᶜ) h2,
      (isClosed_Ici.closure_subset_iff.mpr (axisInnerSlice_subset_Ici B r η i)) ht.1.1⟩

theorem iidAxisTailMeasure_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    iidAxisTailMeasure ι α B =
      ∑ i : ι, paretoTailMeasure α {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} := by
  have hsum_apply : ∀ (s : Finset ι) (ν : ι → Measure (ι → ℝ)),
      (∑ i ∈ s, ν i) B = ∑ i ∈ s, ν i B := by
    intro s ν
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [iidAxisTailMeasure, hsum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (measurable_update_zero i) hB, paretoTailMeasure_eq_inter_Ioi]; rfl

theorem iidAxisTailMeasure_real_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {α r : ℝ}
    (hα : 0 < α) (hr : 0 < r) {B : Set (ι → ℝ)} (hB_sep : ∀ y ∈ B, ∃ i, r ≤ |y i|)
    (hB : MeasurableSet B) :
    (iidAxisTailMeasure ι α).real B =
      ∑ i : ι, (paretoTailMeasure α).real
        {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} := by
  have hsub_i : ∀ i : ι,
      {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} ⊆ Set.Ici r := by
    intro i t ht
    obtain ⟨j, hj⟩ := hB_sep (Function.update (0 : ι → ℝ) i t) ht.2
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, abs_of_pos ht.1] at hj; exact hj
    · simp only [Function.update_of_ne hji, Pi.zero_apply, abs_zero] at hj; linarith
  have hfin_i : ∀ i : ι,
      paretoTailMeasure α {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} ≠ ⊤ :=
    fun i ↦ (paretoTailMeasure_lt_top_of_subset_Ici hα hr (hsub_i i)).ne
  rw [Measure.real, iidAxisTailMeasure_apply α hB, ENNReal.toReal_sum fun i _ ↦ hfin_i i]; rfl

private lemma tendsto_measureReal_Ioi_atTop_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) :
    Tendsto (fun x : ℝ ↦ μ.real {ω | x < X ω}) atTop (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ ↦ μ.real {ω | (n : ℝ) < X ω}) atTop (𝓝 0) := by
    have hinter : (⋂ n : ℕ, {ω | (n : ℝ) < X ω}) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨n, hn⟩ := exists_nat_gt (X ω); exact ⟨n, hn.le⟩
    have hanti : Antitone fun n : ℕ ↦ {ω | (n : ℝ) < X ω} := fun m n hmn ω hω ↦ by
      dsimp only [mem_ofPred_eq] at hω ⊢
      exact (Nat.cast_le.mpr hmn).trans_lt hω
    have ht := tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_lt measurable_const hX).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ _⟩
    rw [hinter, measure_empty] at ht
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  refine tendsto_of_ub_of_lb ?_ ?_
  · intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq ε hε
    refine ⟨fun _ ↦ μ.real {ω | (N : ℝ) < X ω}, μ.real {ω | (N : ℝ) < X ω}, ?_,
      tendsto_const_nhds,
      eventually_ge_atTop (N : ℝ) |>.mono fun x hx ↦ measureReal_mono fun ω hω ↦ hx.trans_lt hω⟩
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this; linarith
  · intro ε hε
    exact ⟨fun _ ↦ 0, 0, by linarith, tendsto_const_nhds,
      Eventually.of_forall fun _ ↦ measureReal_nonneg⟩

private lemma tendsto_iid_overlap_div_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} {noiseLaw : Measure ℝ}
    {ε : ι → Ω → ℝ} (hε : IsIIDSample ε noiseLaw μ) {α : ℝ} {i₀ : ι}
    (hrv : IsRVPos μ (ε i₀) α) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x ↦ μ.real (⋃ p ∈ (Finset.univ : Finset ι).offDiag,
        {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω}) / μ.real {ω | x < ε i₀ ω})
      atTop (𝓝 0) := by
  have : Nonempty ι := ⟨i₀⟩
  have : IsProbabilityMeasure μ := hε.isProbabilityMeasure_left
  have hpair : ∀ p ∈ (Finset.univ : Finset ι).offDiag,
      Tendsto (fun x ↦ μ.real {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω} /
        μ.real {ω | x < ε i₀ ω}) atTop (𝓝 0) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hlim : Tendsto (fun x ↦ (μ.real {ω | δ * x < ε i₀ ω} / μ.real {ω | x < ε i₀ ω}) *
        μ.real {ω | δ * x < ε i₀ ω}) atTop (𝓝 (δ ^ (-α) * 0)) :=
      (hrv.tendsto_tail_Ioi_div hδ).mul
        ((tendsto_measureReal_Ioi_atTop_zero hrv.measurable).comp (tendsto_id.const_mul_atTop hδ))
    rw [mul_zero] at hlim
    refine hlim.congr fun x ↦ ?_
    have hmeas_eq : μ.real {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω} =
        μ.real {ω | δ * x < ε i₀ ω} * μ.real {ω | δ * x < ε i₀ ω} := by
      have h1 : {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω} =
          (ε p.1 ⁻¹' Set.Ioi (δ * x)) ∩ (ε p.2 ⁻¹' Set.Ioi (δ * x)) := rfl
      rw [h1, Measure.real,
        (hε.iIndepFun.indepFun hne).measure_inter_preimage_eq_mul
          (Set.Ioi (δ * x)) (Set.Ioi (δ * x)) measurableSet_Ioi measurableSet_Ioi,
        ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
      exact congrArg₂ (· * ·)
        (IsIIDSample.measureReal_Ioi_eq hε p.1 i₀ (δ * x))
        (IsIIDSample.measureReal_Ioi_eq hε p.2 i₀ (δ * x))
    rw [hmeas_eq, mul_div_right_comm]
  refine tendsto_of_ub_of_lb ?_ ?_
  · intro η hη
    refine ⟨_, 0, by linarith,
      by simpa using tendsto_finset_sum_atTop (Finset.univ : Finset ι).offDiag hpair,
      Eventually.of_forall fun x ↦ ?_⟩
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (measureReal_biUnion_finset_le _ _) measureReal_nonneg
  · intro η hη
    exact ⟨fun _ ↦ 0, 0, by linarith, tendsto_const_nhds,
      Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg⟩

private lemma countable_measure_pos_of_pairwiseDisjoint {ν : Measure ℝ} [IsFiniteMeasure ν]
    {S : ℝ → Set ℝ} (hmeas : ∀ η, MeasurableSet (S η))
    (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b)) :
    {η : ℝ | 0 < ν (S η)}.Countable := by
  have hunion : {η : ℝ | 0 < ν (S η)} =
      ⋃ n : ℕ, {η : ℝ | ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ ν (S η)} := by
    ext η; simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hpos
      by_cases htop : ν (S η) = ⊤
      · exact ⟨0, by simp [htop]⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' htop)
        exact ⟨n, by rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal hn.le⟩
    · rintro ⟨n, hle⟩; exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hle
  rw [hunion]
  refine Set.countable_iUnion fun n ↦ ?_
  refine Set.Finite.countable ?_
  by_contra hinf
  have hinf' : {η : ℝ | ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ ν (S η)}.Infinite := hinf
  obtain ⟨k, hk⟩ := exists_nat_gt ((ν Set.univ).toReal * (n + 1 : ℝ))
  obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq k
  have hsum_le : ∑ η ∈ s, ν (S η) ≤ ν Set.univ := by
    rw [← measure_biUnion_finset (fun η₁ _ η₂ _ hne ↦ hdisj hne) (fun η _ ↦ hmeas η)]
    exact measure_mono (subset_univ _)
  have hcard_le : (s.card : ℝ) * (1 / (n + 1 : ℝ)) ≤ (ν Set.univ).toReal := by
    have h1 : (s.card : ℝ≥0∞) * ENNReal.ofReal (1 / (n + 1 : ℝ)) ≤ ∑ η ∈ s, ν (S η) :=
      (by simp : (s.card : ℝ≥0∞) * ENNReal.ofReal (1 / (n + 1 : ℝ)) =
        ∑ _ ∈ s, ENNReal.ofReal (1 / (n + 1 : ℝ))).trans_le
        (Finset.sum_le_sum fun η hη ↦ hs_sub hη)
    have h2 := ENNReal.toReal_mono (measure_ne_top ν Set.univ) (h1.trans hsum_le)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h2
  rw [hs_card, mul_one_div, div_le_iff₀ (by positivity)] at hcard_le; linarith

private lemma frontier_thickening_subset_infDist_eq {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (η : ℝ) :
    frontier (Metric.thickening η S) ⊆ {y : ι → ℝ | Metric.infDist y S = η} := by
  by_cases hSne : S.Nonempty
  · rw [show Metric.thickening η S = {y : ι → ℝ | Metric.infDist y S < η} from by
      ext y; exact Metric.mem_thickening_iff_infDist_lt hSne]
    intro y hy
    have hcl2 : y ∈ closure {y : ι → ℝ | η ≤ Metric.infDist y S} := by
      have hcomp :
          {y : ι → ℝ | Metric.infDist y S < η}ᶜ = {y : ι → ℝ | η ≤ Metric.infDist y S} := by
        ext z; simp [not_lt]
      have hy2 : y ∈ closure ({y : ι → ℝ | Metric.infDist y S < η}ᶜ) := by
        rw [closure_compl]
        exact hy.2
      rwa [hcomp] at hy2
    exact le_antisymm
      ((isClosed_le (Metric.continuous_infDist_pt S) continuous_const).closure_subset_iff.mpr
        (fun _ hz ↦ le_of_lt hz) hy.1)
      ((isClosed_le continuous_const (Metric.continuous_infDist_pt S)).closure_subset_iff.mpr
        (fun _ hz ↦ hz) hcl2)
  · rw [not_nonempty_iff_eq_empty] at hSne; subst hSne; simp

private lemma exists_good_thickening_radius {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α r δ : ℝ} (hα : 0 < α) (hr : 0 < r) (hδ : 0 < δ) (B : Set (ι → ℝ)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) δ, ∀ i : ι,
      paretoTailMeasure α ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹'
        frontier (Metric.thickening η B) ∩ Set.Ici (r / 2)) = 0 ∧
      paretoTailMeasure α ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹'
        frontier (Metric.thickening η Bᶜ) ∩ Set.Ici (r / 2)) = 0 := by
  let ν : Measure ℝ := (paretoTailMeasure α).restrict (Set.Ici (r / 2))
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact paretoTailMeasure_lt_top_of_subset_Ici hα (half_pos hr) subset_rfl⟩
  let bad1 : ι → Set ℝ := fun i ↦ {η : ℝ | (0 : ℝ≥0∞) < ν
    ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' {y : ι → ℝ | Metric.infDist y B = η})}
  let bad2 : ι → Set ℝ := fun i ↦ {η : ℝ | (0 : ℝ≥0∞) < ν
    ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' {y : ι → ℝ | Metric.infDist y Bᶜ = η})}
  have hbad1_cnt : ∀ i : ι, (bad1 i).Countable := fun i ↦
    countable_measure_pos_of_pairwiseDisjoint
      (fun η ↦ (isClosed_singleton.preimage (Metric.continuous_infDist_pt B)).measurableSet.preimage
        (measurable_update_zero i))
      (fun η₁ η₂ hne ↦ disjoint_left.mpr fun t ht1 ht2 ↦ by
        simp only [mem_preimage, mem_ofPred_eq] at ht1 ht2; exact hne (ht1.symm.trans ht2))
  have hbad2_cnt : ∀ i : ι, (bad2 i).Countable := fun i ↦
    countable_measure_pos_of_pairwiseDisjoint
      (fun η ↦
        (isClosed_singleton.preimage (Metric.continuous_infDist_pt Bᶜ)).measurableSet.preimage
          (measurable_update_zero i))
      (fun η₁ η₂ hne ↦ disjoint_left.mpr fun t ht1 ht2 ↦ by
        simp only [mem_preimage, mem_ofPred_eq] at ht1 ht2; exact hne (ht1.symm.trans ht2))
  let C : Set ℝ := (⋃ i : ι, bad1 i) ∪ (⋃ i : ι, bad2 i)
  have hC_cnt : C.Countable :=
    (Set.countable_iUnion hbad1_cnt).union (Set.countable_iUnion hbad2_cnt)
  have hdiff_ne : (Set.Ioo (0 : ℝ) δ \ C).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro hemp
    have hvol0 : volume (Set.Ioo (0 : ℝ) δ) = 0 :=
      measure_mono_null (sdiff_eq_empty.mp hemp) (hC_cnt.measure_zero volume)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hvol0; linarith
  obtain ⟨η, hη_ioo, hη_notC⟩ := hdiff_ne
  refine ⟨η, hη_ioo, fun i ↦ ?_⟩
  simp only [C, mem_union, mem_iUnion, not_or, not_exists] at hη_notC
  have h1 : ν ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹'
      {y | Metric.infDist y B = η}) = 0 :=
    le_antisymm (not_lt.mp (hη_notC.1 i)) bot_le
  have h2 : ν ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹'
      {y | Metric.infDist y Bᶜ = η}) = 0 :=
    le_antisymm (not_lt.mp (hη_notC.2 i)) bot_le
  rw [Measure.restrict_apply' measurableSet_Ici] at h1 h2
  exact ⟨measure_mono_null (inter_subset_inter_left _ (Set.preimage_mono
      (frontier_thickening_subset_infDist_eq B η))) h1,
    measure_mono_null (inter_subset_inter_left _ (Set.preimage_mono
      (frontier_thickening_subset_infDist_eq Bᶜ η))) h2⟩

private lemma tendsto_axisThickSlice_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {B : Set (ι → ℝ)} (hB_sep : ∀ y ∈ B, ∃ i, r ≤ |y i|)
    (hmeasB : MeasurableSet B) (hfrontB : iidAxisTailMeasure ι α (frontier B) = 0)
    {η_seq : ℕ → ℝ} (hη_pos : ∀ m, 0 < η_seq m)
    (hη_tendsto : Tendsto η_seq atTop (𝓝 0)) (i : ι) :
    Tendsto (fun m : ℕ ↦ (paretoTailMeasure α).real (axisThickSlice B r (η_seq m) i))
      atTop (𝓝 ((paretoTailMeasure α).real
        {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B})) := by
  have hfront_i : paretoTailMeasure α
      ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' frontier B ∩ Set.Ioi 0) = 0 := by
    rw [iidAxisTailMeasure_apply α isClosed_frontier.measurableSet] at hfrontB
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ bot_le)).mp
      hfrontB i (Finset.mem_univ i)
    convert h0 using 2
    ext t
    simp [and_comm]
  have hfin_cl : paretoTailMeasure α (axisClosureSlice B r i) ≠ ⊤ :=
    (paretoTailMeasure_lt_top_of_subset_Ici hα (half_pos hr) (axisClosureSlice_subset_Ici B r i)).ne
  have hcl_eq : (paretoTailMeasure α).real (axisClosureSlice B r i) =
      (paretoTailMeasure α).real {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} := by
    have hsub1 :
        {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} ⊆ axisClosureSlice B r i := by
      intro t ht
      obtain ⟨j, hj⟩ := hB_sep (Function.update (0 : ι → ℝ) i t) ht.2
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, abs_of_pos ht.1] at hj
        exact ⟨by simp only [mem_Ioi]; linarith, subset_closure ht.2⟩
      · simp only [Function.update_of_ne hji, Pi.zero_apply, abs_zero] at hj; linarith
    have hdiff_sub :
        axisClosureSlice B r i \ {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} ⊆
        (fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' frontier B ∩ Set.Ioi 0 := fun t ht ↦
      ⟨⟨ht.1.2, fun hint ↦ ht.2 ⟨(half_pos hr).trans ht.1.1, interior_subset hint⟩⟩,
        (half_pos hr).trans ht.1.1⟩
    have hdiff0 : paretoTailMeasure α
        (axisClosureSlice B r i \ {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B}) = 0 :=
      measure_mono_null hdiff_sub hfront_i
    have hmeas_b : MeasurableSet {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} :=
      measurableSet_Ioi.inter (hmeasB.preimage (measurable_update_zero i))
    have hdiff_real : (paretoTailMeasure α).real
        (axisClosureSlice B r i \ {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B}) = 0 := by
      simp only [Measure.real, hdiff0, ENNReal.toReal_zero]
    linarith [measureReal_sdiff (μ := paretoTailMeasure α) hsub1 hmeas_b hfin_cl]
  rw [← hcl_eq]
  have h_outer_seq : Tendsto (fun k : ℕ ↦ (paretoTailMeasure α).real
      (axisThickSlice B r (1 / (k + 1 : ℝ)) i))
      atTop (𝓝 ((paretoTailMeasure α).real (axisClosureSlice B r i))) := by
    have hanti : Antitone fun k : ℕ ↦ axisThickSlice B r (1 / (k + 1 : ℝ)) i := fun m n hmn ↦
      inter_subset_inter_right _ (Set.preimage_mono (Metric.thickening_mono
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1)) B))
    have hinter : (⋂ k : ℕ, axisThickSlice B r (1 / (k + 1 : ℝ)) i) = axisClosureSlice B r i := by
      ext t; simp only [mem_iInter, axisThickSlice, axisClosureSlice, mem_inter_iff, mem_preimage,
        Metric.mem_thickening_iff]
      constructor
      · intro ht
        refine ⟨(ht 0).1, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨y, hyB, hdist⟩ := (ht k).2
        exact ⟨y, hyB, hdist.trans hk⟩
      · intro ht k
        obtain ⟨y, hyB, hdist⟩ :=
          Metric.mem_closure_iff.mp ht.2 (1 / (k + 1 : ℝ)) (by positivity)
        exact ⟨ht.1, y, hyB, hdist⟩
    have hfin0 : paretoTailMeasure α (axisThickSlice B r (1 / ((0 : ℕ) + 1 : ℝ)) i) ≠ ⊤ :=
      (paretoTailMeasure_lt_top_of_subset_Ici hα (half_pos hr)
        (axisThickSlice_subset_Ici B r _ i)).ne
    have ht := tendsto_measure_iInter_atTop (μ := paretoTailMeasure α)
      (fun k : ℕ ↦ (measurableSet_axisThickSlice B r (1 / (k + 1 : ℝ)) i).nullMeasurableSet)
      hanti ⟨0, hfin0⟩
    rw [hinter] at ht; exact (ENNReal.tendsto_toReal hfin_cl).comp ht
  rw [Metric.tendsto_atTop] at h_outer_seq ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := h_outer_seq ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hη_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (K + 1 : ℝ))))
  refine ⟨M₀, fun m hm ↦ ?_⟩
  have hsub1 : axisClosureSlice B r i ⊆ axisThickSlice B r (η_seq m) i :=
    inter_subset_inter_right _ (Set.preimage_mono (Metric.closure_subset_thickening (hη_pos m) B))
  have hsub2 : axisThickSlice B r (η_seq m) i ⊆ axisThickSlice B r (1 / (K + 1 : ℝ)) i :=
    inter_subset_inter_right _ (Set.preimage_mono (Metric.thickening_mono (hM₀ m hm).le B))
  have hfin_W : paretoTailMeasure α (axisThickSlice B r (1 / (K + 1 : ℝ)) i) ≠ ⊤ :=
    (paretoTailMeasure_lt_top_of_subset_Ici hα (half_pos hr) (axisThickSlice_subset_Ici B r _ i)).ne
  have hle_lo := measureReal_mono hsub1 (ne_top_of_le_ne_top hfin_W (measure_mono hsub2))
  have hle_hi := measureReal_mono hsub2 (μ := paretoTailMeasure α)
  have hK_le : (paretoTailMeasure α).real (axisThickSlice B r (1 / (K + 1 : ℝ)) i) -
      (paretoTailMeasure α).real (axisClosureSlice B r i) < ε := by
    have := hK K le_rfl; rw [Real.dist_eq] at this; exact (le_abs_self _).trans_lt this
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_lo)]; linarith

private lemma tendsto_axisInnerSlice_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {B : Set (ι → ℝ)} (hB_sep : ∀ y ∈ B, ∃ i, r ≤ |y i|)
    (hfrontB : iidAxisTailMeasure ι α (frontier B) = 0)
    {η_seq : ℕ → ℝ} (hη_pos : ∀ m, 0 < η_seq m)
    (hη_tendsto : Tendsto η_seq atTop (𝓝 0)) (i : ι) :
    Tendsto (fun m : ℕ ↦ (paretoTailMeasure α).real (axisInnerSlice B r (η_seq m) i))
      atTop (𝓝 ((paretoTailMeasure α).real
        {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B})) := by
  have hfront_i : paretoTailMeasure α
      ((fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' frontier B ∩ Set.Ioi 0) = 0 := by
    rw [iidAxisTailMeasure_apply α isClosed_frontier.measurableSet] at hfrontB
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ bot_le)).mp
      hfrontB i (Finset.mem_univ i)
    convert h0 using 2
    ext t
    simp [and_comm]
  have hfin_int : paretoTailMeasure α (axisInteriorSlice B r i) ≠ ⊤ :=
    (paretoTailMeasure_lt_top_of_subset_Ici hα (half_pos hr)
      (axisInteriorSlice_subset_Ici B r i)).ne
  have hint_eq : (paretoTailMeasure α).real (axisInteriorSlice B r i) =
      (paretoTailMeasure α).real {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} := by
    have hfin_b : paretoTailMeasure α
        {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} ≠ ⊤ := by
      refine (paretoTailMeasure_lt_top_of_subset_Ici hα hr fun t ht ↦ ?_).ne
      obtain ⟨j, hj⟩ := hB_sep (Function.update (0 : ι → ℝ) i t) ht.2
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, abs_of_pos ht.1] at hj; exact hj
      · simp only [Function.update_of_ne hji, Pi.zero_apply, abs_zero] at hj; linarith
    have hsub1 :
        axisInteriorSlice B r i ⊆ {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} :=
      fun t ht ↦ ⟨(half_pos hr).trans ht.1, interior_subset ht.2⟩
    have hdiff_sub :
        {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} \ axisInteriorSlice B r i ⊆
        (fun t : ℝ ↦ Function.update (0 : ι → ℝ) i t) ⁻¹' frontier B ∩ Set.Ioi 0 := by
      intro t ht
      have hr2 : r / 2 < t := by
        obtain ⟨j, hj⟩ := hB_sep (Function.update (0 : ι → ℝ) i t) ht.1.2
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, abs_of_pos ht.1.1] at hj; linarith
        · simp only [Function.update_of_ne hji, Pi.zero_apply, abs_zero] at hj; linarith
      exact ⟨⟨subset_closure ht.1.2, fun hint ↦ ht.2 ⟨hr2, hint⟩⟩, ht.1.1⟩
    have hdiff0 : paretoTailMeasure α
        ({t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} \ axisInteriorSlice B r i) = 0 :=
      measure_mono_null hdiff_sub hfront_i
    have hmeas_int : MeasurableSet (axisInteriorSlice B r i) :=
      measurableSet_Ioi.inter (isOpen_interior.measurableSet.preimage (measurable_update_zero i))
    have hdiff_real : (paretoTailMeasure α).real
        ({t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} \ axisInteriorSlice B r i) = 0 := by
      simp only [Measure.real, hdiff0, ENNReal.toReal_zero]
    linarith [measureReal_sdiff (μ := paretoTailMeasure α)
      hsub1 hmeas_int hfin_b]
  rw [← hint_eq]
  have h_inner_seq : Tendsto (fun k : ℕ ↦ (paretoTailMeasure α).real
      (axisInnerSlice B r (1 / (k + 1 : ℝ)) i))
      atTop (𝓝 ((paretoTailMeasure α).real (axisInteriorSlice B r i))) := by
    have hmono : Monotone fun k : ℕ ↦ axisInnerSlice B r (1 / (k + 1 : ℝ)) i := fun m n hmn ↦
      inter_subset_inter_right _ (Set.preimage_mono (compl_subset_compl.mpr
        (Metric.thickening_mono (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1)) Bᶜ)))
    have hunion : (⋃ k : ℕ, axisInnerSlice B r (1 / (k + 1 : ℝ)) i) = axisInteriorSlice B r i := by
      ext t; simp only [mem_iUnion, axisInnerSlice, axisInteriorSlice, mem_inter_iff, mem_preimage,
        mem_compl_iff, Metric.mem_thickening_iff]
      constructor
      · rintro ⟨k, ht1, ht2⟩
        refine ⟨ht1, mem_interior.mpr
          ⟨Metric.ball (Function.update (0 : ι → ℝ) i t) (1 / (k + 1 : ℝ)),
          fun y hy ↦ by
            by_contra hyBc
            exact ht2 ⟨y, hyBc, dist_comm y (Function.update (0 : ι → ℝ) i t) ▸
              Metric.mem_ball.mp hy⟩,
          Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩⟩
      · rintro ⟨ht1, ht2⟩
        obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ ht2
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ'
        exact ⟨k, ht1, fun ⟨y, hyBc, hdist⟩ ↦
          hyBc (interior_subset (hball (Metric.mem_ball.mpr
            (dist_comm y (Function.update (0 : ι → ℝ) i t) ▸ hdist.trans hk))))⟩
    have ht := tendsto_measure_iUnion_atTop (μ := paretoTailMeasure α) hmono
    rw [hunion] at ht; exact (ENNReal.tendsto_toReal hfin_int).comp ht
  rw [Metric.tendsto_atTop] at h_inner_seq ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := h_inner_seq ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hη_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (K + 1 : ℝ))))
  refine ⟨M₀, fun m hm ↦ ?_⟩
  have hsub1 : axisInnerSlice B r (1 / (K + 1 : ℝ)) i ⊆ axisInnerSlice B r (η_seq m) i :=
    inter_subset_inter_right _ (Set.preimage_mono (compl_subset_compl.mpr
      (Metric.thickening_mono (hM₀ m hm).le Bᶜ)))
  have hsub2 : axisInnerSlice B r (η_seq m) i ⊆ axisInteriorSlice B r i := fun t ht ↦
    ⟨ht.1, mem_interior.mpr ⟨Metric.ball (Function.update (0 : ι → ℝ) i t) (η_seq m),
      fun y hy ↦ by
        by_contra hyBc
        exact ht.2 ((Metric.mem_thickening_iff (E := Bᶜ)).mpr
          ⟨y, hyBc, dist_comm y (Function.update (0 : ι → ℝ) i t) ▸ Metric.mem_ball.mp hy⟩),
      Metric.isOpen_ball, Metric.mem_ball_self (hη_pos m)⟩⟩
  have hle_lo := measureReal_mono hsub1 (ne_top_of_le_ne_top hfin_int (measure_mono hsub2))
  have hle_hi := measureReal_mono hsub2 (μ := paretoTailMeasure α)
  have hK_le : (paretoTailMeasure α).real (axisInteriorSlice B r i) -
      (paretoTailMeasure α).real (axisInnerSlice B r (1 / (K + 1 : ℝ)) i) < ε := by
    have := hK K le_rfl; rw [Real.dist_eq, abs_sub_comm] at this
    exact (le_abs_self _).trans_lt this
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_hi)]; linarith

/-- Lemma  (set vague convergence): for an i.i.d. vector `ε = (ε_i)_{i ∈ ι}`
with `ε_i ∈ RV_+(α)` (`0 ≤ ε_i`), `ℙ(x^{-1} ε ∈ B) / ℙ(ε_{i₀} > x) → ν_ε(B)` as `x → ∞` for every
Borel set `B` separated from `0` with `ν_ε(∂B) = 0`. -/
theorem vagueTendsto_iidAxisTailMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {noiseLaw : Measure ℝ}
    {ε : ι → Ω → ℝ} (hε : IsIIDSample ε noiseLaw μ) {α : ℝ}
    (hrv : ∀ i, IsRVPos μ (ε i) α) (i₀ : ι)
    {B : Set (ι → ℝ)} {r : ℝ} (hr : 0 < r) (hB_sep : ∀ y ∈ B, ∃ i, r ≤ |y i|)
    (hmeasB : MeasurableSet B) (hfrontB : iidAxisTailMeasure ι α (frontier B) = 0) :
    Tendsto (fun x ↦ μ.real {ω | (fun i ↦ x⁻¹ * ε i ω) ∈ B} / μ.real {ω | x < ε i₀ ω})
      atTop (𝓝 ((iidAxisTailMeasure ι α).real B)) := by
  have : Nonempty ι := ⟨i₀⟩
  have : IsProbabilityMeasure μ := hε.isProbabilityMeasure_left
  have hα : 0 < α := (hrv i₀).alpha_pos
  have hnonneg : ∀ i ω, 0 ≤ ε i ω := fun i ω ↦ (hrv i).nonneg ω
  choose η_seq hη_ioo hη_good using fun m : ℕ ↦
    exists_good_thickening_radius hα hr
      (lt_min hr (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))) B
  have hη_pos : ∀ m, 0 < η_seq m := fun m ↦ (hη_ioo m).1
  have hη_tendsto : Tendsto η_seq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ)))
      tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ (hη_pos m).le)
      fun m ↦ ((hη_ioo m).2.trans_le (min_le_right _ _)).le
  have hU_lim : ∀ m i, Tendsto
      (fun x ↦ μ.real {ω | ε i ω ∈ (fun t ↦ x * t) '' axisThickSlice B r (η_seq m) i} /
        μ.real {ω | x < ε i₀ ω})
      atTop (𝓝 ((paretoTailMeasure α).real (axisThickSlice B r (η_seq m) i))) := fun m i ↦ by
    have h1 := (vagueTendsto_paretoTailMeasure_iff_isRVPos hα (hε.measurable i) (hnonneg i)).mp
      (hrv i) (axisThickSlice B r (η_seq m) i) (r / 2) (half_pos hr)
      (axisThickSlice_subset_Ici B r (η_seq m) i) (measurableSet_axisThickSlice B r (η_seq m) i)
      (paretoTailMeasure_frontier_axisThickSlice_eq_zero (hη_good m i).1)
    exact h1.congr fun x ↦ by rw [IsIIDSample.measureReal_Ioi_eq hε i i₀ x]
  have hL_lim : ∀ m i, Tendsto
      (fun x ↦ μ.real {ω | ε i ω ∈ (fun t ↦ x * t) '' axisInnerSlice B r (η_seq m) i} /
        μ.real {ω | x < ε i₀ ω})
      atTop (𝓝 ((paretoTailMeasure α).real (axisInnerSlice B r (η_seq m) i))) := fun m i ↦ by
    have h1 := (vagueTendsto_paretoTailMeasure_iff_isRVPos hα (hε.measurable i) (hnonneg i)).mp
      (hrv i) (axisInnerSlice B r (η_seq m) i) (r / 2) (half_pos hr)
      (axisInnerSlice_subset_Ici B r (η_seq m) i) (measurableSet_axisInnerSlice B r (η_seq m) i)
      (paretoTailMeasure_frontier_axisInnerSlice_eq_zero (hη_good m i).2)
    exact h1.congr fun x ↦ by rw [IsIIDSample.measureReal_Ioi_eq hε i i₀ x]
  rw [iidAxisTailMeasure_real_eq hα hr hB_sep hmeasB]
  refine tendsto_of_ub_of_lb ?_ ?_
  · intro ε_tol hε_tol
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp
      (tendsto_finset_sum_atTop (Finset.univ : Finset ι) fun i _ ↦
        tendsto_axisThickSlice_real hα hr hB_sep hmeasB hfrontB hη_pos hη_tendsto i) ε_tol hε_tol
    set δ := η_seq m / 2
    have hδ_pos : 0 < δ := half_pos (hη_pos m)
    have hη_lt_r : η_seq m < r := (hη_ioo m).2.trans_le (min_le_left _ _)
    have hlim_hi : ∑ i : ι, (paretoTailMeasure α).real (axisThickSlice B r (η_seq m) i) + 0 ≤
        ∑ i : ι, (paretoTailMeasure α).real
          {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} + ε_tol := by
      have := hm m le_rfl; rw [Real.dist_eq] at this; linarith [(le_abs_self _).trans_lt this]
    refine ⟨fun x ↦
        (∑ i : ι, μ.real {ω | ε i ω ∈ (fun t ↦ x * t) '' axisThickSlice B r (η_seq m) i} /
          μ.real {ω | x < ε i₀ ω}) +
        μ.real (⋃ p ∈ (Finset.univ : Finset ι).offDiag,
          {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω}) / μ.real {ω | x < ε i₀ ω},
      ∑ i : ι, (paretoTailMeasure α).real (axisThickSlice B r (η_seq m) i) + 0, hlim_hi,
      (tendsto_finset_sum_atTop Finset.univ fun i _ ↦ hU_lim m i).add
        (tendsto_iid_overlap_div_zero hε (hrv i₀) hδ_pos), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hcov : {ω | (fun i ↦ x⁻¹ * ε i ω) ∈ B} ⊆
        (⋃ i : ι, {ω | ε i ω ∈ (fun t ↦ x * t) '' axisThickSlice B r (η_seq m) i}) ∪
        (⋃ p ∈ (Finset.univ : Finset ι).offDiag,
          {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω}) := by
      intro ω hω
      by_cases hov : ω ∈ ⋃ p ∈ (Finset.univ : Finset ι).offDiag,
          {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω}
      · exact Or.inr hov
      · left
        obtain ⟨i, hi⟩ := hB_sep (fun j ↦ x⁻¹ * ε j ω) hω
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx.le) (hnonneg i ω))] at hi
        refine mem_iUnion.mpr ⟨i, ?_⟩
        rw [image_mul_left_eq_preimage hx]
        refine ⟨by simp only [mem_Ioi]; linarith, Metric.mem_thickening_iff.mpr
          ⟨fun j ↦ x⁻¹ * ε j ω, hω, dist_pi_lt_iff (hη_pos m) |>.mpr fun j ↦ ?_⟩⟩
        by_cases hji : j = i
        · subst hji; simp [hη_pos m]
        · dsimp only
          rw [Function.update_of_ne hji, Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
            abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx.le) (hnonneg j ω))]
          have hgt_i : δ * x < ε i ω := by
            have h1 : δ < x⁻¹ * ε i ω := by linarith [show δ = η_seq m / 2 from rfl]
            rwa [lt_inv_mul_iff₀ hx, mul_comm] at h1
          have hle_j' : x⁻¹ * ε j ω ≤ δ := by
            rw [inv_mul_le_iff₀ hx, mul_comm]
            exact not_lt.mp fun hgt_j ↦ hov (mem_iUnion₂.mpr ⟨(i, j), Finset.mem_offDiag.mpr
              ⟨Finset.mem_univ i, Finset.mem_univ j, Ne.symm hji⟩, hgt_i, hgt_j⟩)
          linarith [show δ = η_seq m / 2 from rfl, hη_pos m]
    rw [← Finset.sum_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
    calc μ.real {ω | (fun i ↦ x⁻¹ * ε i ω) ∈ B}
        ≤ μ.real ((⋃ i : ι, {ω | ε i ω ∈ (fun t ↦ x * t) '' axisThickSlice B r (η_seq m) i}) ∪
            (⋃ p ∈ (Finset.univ : Finset ι).offDiag,
              {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω})) := measureReal_mono hcov
      _ ≤ μ.real (⋃ i : ι, {ω | ε i ω ∈ (fun t ↦ x * t) '' axisThickSlice B r (η_seq m) i}) +
            μ.real (⋃ p ∈ (Finset.univ : Finset ι).offDiag,
              {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω}) := measureReal_union_le _ _
      _ ≤ (∑ i : ι, μ.real {ω | ε i ω ∈ (fun t ↦ x * t) '' axisThickSlice B r (η_seq m) i}) +
            μ.real (⋃ p ∈ (Finset.univ : Finset ι).offDiag,
              {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω}) := by
          gcongr; simpa using measureReal_biUnion_finset_le (Finset.univ : Finset ι)
            fun i ↦ {ω | ε i ω ∈ (fun t ↦ x * t) '' axisThickSlice B r (η_seq m) i}
  · intro ε_tol hε_tol
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp
      (tendsto_finset_sum_atTop (Finset.univ : Finset ι) fun i _ ↦
        tendsto_axisInnerSlice_real hα hr hB_sep hfrontB hη_pos hη_tendsto i) ε_tol hε_tol
    set δ := η_seq m / 2
    have hδ_pos : 0 < δ := half_pos (hη_pos m)
    have hη_lt_r : η_seq m < r := (hη_ioo m).2.trans_le (min_le_left _ _)
    have hlim_lo : ∑ i : ι, (paretoTailMeasure α).real
          {t : ℝ | 0 < t ∧ Function.update (0 : ι → ℝ) i t ∈ B} - ε_tol ≤
        ∑ i : ι, (paretoTailMeasure α).real (axisInnerSlice B r (η_seq m) i) -
          ∑ _ : ι, (0 : ℝ) := by
      simp only [Finset.sum_const_zero, sub_zero]
      have := hm m le_rfl; rw [Real.dist_eq, abs_sub_comm] at this
      linarith [(le_abs_self _).trans_lt this]
    refine ⟨fun x ↦
        (∑ i : ι, μ.real {ω | ε i ω ∈ (fun t ↦ x * t) '' axisInnerSlice B r (η_seq m) i} /
          μ.real {ω | x < ε i₀ ω}) -
        ∑ _ : ι, μ.real (⋃ p ∈ (Finset.univ : Finset ι).offDiag,
          {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω}) / μ.real {ω | x < ε i₀ ω},
      ∑ i : ι, (paretoTailMeasure α).real (axisInnerSlice B r (η_seq m) i) - ∑ _ : ι, (0 : ℝ),
      hlim_lo,
      (tendsto_finset_sum_atTop Finset.univ fun i _ ↦ hL_lim m i).sub
        (tendsto_finset_sum_atTop Finset.univ fun _ _ ↦
          tendsto_iid_overlap_div_zero hε (hrv i₀) hδ_pos),
      ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    let O_x := ⋃ p ∈ (Finset.univ : Finset ι).offDiag, {ω | δ * x < ε p.1 ω ∧ δ * x < ε p.2 ω}
    let A_x : ι → Set Ω := fun i ↦
      {ω | ε i ω ∈ (fun t ↦ x * t) '' axisInnerSlice B r (η_seq m) i} \ O_x
    have hdisj_A : PairwiseDisjoint (Finset.univ : Finset ι) A_x := by
      intro i _ j _ hij; rw [Function.onFun, disjoint_left]; intro ω h1 h2; apply h1.2
      have h1' := h1.1; have h2' := h2.1
      rw [image_mul_left_eq_preimage hx] at h1' h2'
      refine mem_iUnion₂.mpr
        ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, ?_, ?_⟩
      · have hgt : δ < x⁻¹ * ε i ω := by
          have hr2 : r / 2 < x⁻¹ * ε i ω := h1'.1
          linarith [show δ = η_seq m / 2 from rfl]
        rwa [lt_inv_mul_iff₀ hx, mul_comm] at hgt
      · have hgt : δ < x⁻¹ * ε j ω := by
          have hr2 : r / 2 < x⁻¹ * ε j ω := h2'.1
          linarith [show δ = η_seq m / 2 from rfl]
        rwa [lt_inv_mul_iff₀ hx, mul_comm] at hgt
    have hunion_sub_B : (⋃ i ∈ (Finset.univ : Finset ι), A_x i) ⊆
        {ω | (fun j ↦ x⁻¹ * ε j ω) ∈ B} := by
      intro ω hω; simp only [mem_iUnion, exists_prop] at hω
      obtain ⟨i, _, hAi, hnotO⟩ := hω
      rw [image_mul_left_eq_preimage hx] at hAi
      by_contra hnotB; apply hAi.2
      refine Metric.mem_thickening_iff.mpr ⟨fun j ↦ x⁻¹ * ε j ω, hnotB,
        dist_pi_lt_iff (hη_pos m) |>.mpr fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hη_pos m]
      · dsimp only
        rw [Function.update_of_ne hji, Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx.le) (hnonneg j ω))]
        have hgt_i : δ * x < ε i ω := by
          have hr2 : r / 2 < x⁻¹ * ε i ω := hAi.1
          have h1 : δ < x⁻¹ * ε i ω := by linarith [show δ = η_seq m / 2 from rfl]
          rwa [lt_inv_mul_iff₀ hx, mul_comm] at h1
        have hle_j' : x⁻¹ * ε j ω ≤ δ := by
          rw [inv_mul_le_iff₀ hx, mul_comm]
          exact not_lt.mp fun hgt_j ↦ hnotO (mem_iUnion₂.mpr ⟨(i, j), Finset.mem_offDiag.mpr
            ⟨Finset.mem_univ i, Finset.mem_univ j, Ne.symm hji⟩, hgt_i, hgt_j⟩)
        linarith [show δ = η_seq m / 2 from rfl, hη_pos m]
    have hmeas_O : MeasurableSet O_x := Finset.measurableSet_biUnion _ fun p _ ↦
      (measurableSet_lt measurable_const (hε.measurable p.1)).inter
        (measurableSet_lt measurable_const (hε.measurable p.2))
    have hmeas_A : ∀ i : ι, MeasurableSet (A_x i) := fun i ↦ by
      have h1 :
          MeasurableSet {ω | ε i ω ∈ (fun t ↦ x * t) '' axisInnerSlice B r (η_seq m) i} := by
        rw [image_mul_left_eq_preimage hx]
        exact (measurableSet_axisInnerSlice B r (η_seq m) i).preimage
          ((hε.measurable i).const_mul x⁻¹)
      exact h1.diff hmeas_O
    have hterm_le : ∀ i : ι,
        μ.real {ω | ε i ω ∈ (fun t ↦ x * t) '' axisInnerSlice B r (η_seq m) i} - μ.real O_x ≤
          μ.real (A_x i) := fun i ↦ by
      have hsub_u : {ω | ε i ω ∈ (fun t ↦ x * t) '' axisInnerSlice B r (η_seq m) i} ⊆
          A_x i ∪ O_x := by
        intro ω hω
        by_cases ho : ω ∈ O_x
        · exact Or.inr ho
        · exact Or.inl ⟨hω, ho⟩
      linarith [measureReal_mono (μ := μ) hsub_u, measureReal_union_le (μ := μ) (A_x i) O_x]
    have hsum_le :
        (∑ i : ι, μ.real {ω | ε i ω ∈ (fun t ↦ x * t) '' axisInnerSlice B r (η_seq m) i}) -
          ∑ _ : ι, μ.real O_x ≤ μ.real {ω | (fun j ↦ x⁻¹ * ε j ω) ∈ B} := by
      calc (∑ i : ι, μ.real {ω | ε i ω ∈ (fun t ↦ x * t) '' axisInnerSlice B r (η_seq m) i}) -
            ∑ _ : ι, μ.real O_x
          = ∑ i : ι, (μ.real {ω | ε i ω ∈ (fun t ↦ x * t) '' axisInnerSlice B r (η_seq m) i} -
              μ.real O_x) := by
            rw [Finset.sum_sub_distrib]
        _ ≤ ∑ i : ι, μ.real (A_x i) := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = μ.real (⋃ i ∈ (Finset.univ : Finset ι), A_x i) :=
            (measureReal_biUnion_finset hdisj_A (fun i _ ↦ hmeas_A i)).symm
        _ ≤ μ.real {ω | (fun j ↦ x⁻¹ * ε j ω) ∈ B} := measureReal_mono hunion_sub_B
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
    exact div_le_div_of_nonneg_right hsum_le measureReal_nonneg

end MultivariateIIDTail

end Papers.arxiv_2604_04118
