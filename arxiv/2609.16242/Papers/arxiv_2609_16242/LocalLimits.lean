module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Dhara, Manish Pandey, Leonard J.
   Schulman, "Cascade Surviving Cores via Local Limits", arXiv:2609.16242,
   https://arxiv.org/abs/2609.16242. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16242.Events

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Universal Upper Bound, Equivalent Almost-Locality, and Sum-of-Squares Estimate

Formalization of Theorem 2.2 (`thm:upper-bound`), Lemma 3.2 (`lem:equivalence`), and Lemma 3.3
(`lem:sum-squares`) of Souvik Dhara, Manish Pandey, and Leonard J. Schulman,
*Cascade Surviving Cores via Local Limits* (`arXiv:2609.16242`), under standard Lean axioms.

## Main declarations

- `universal_upper_bound`: universal asymptotic upper bound on `|\mathcal{CS}_{P, n}| / n`
  (Theorem 2.2).
- `equivalent_almost_locality_core`, `equivalent_almost_locality_giant`: equivalence between
  cross-block pair density and almost-locality (Lemma 3.2).
- `sum_squares_estimate_core`, `sum_squares_estimate_giant`: asymptotic sum-of-squares block
  estimate `\eta^2 + o_{R, n, \mathbb{P}}(1)` (Lemma 3.3).

## Source correspondence

- `cascades.tex` (lines 308–313, 406–424), Theorem
  `thm:upper-bound`: `universal_upper_bound`.
- `cascades.tex` (lines 506–544), Lemma `lem:equivalence`:
  `equivalent_almost_locality_core`, `equivalent_almost_locality_giant`.
- `cascades.tex` (lines 545–587), Lemma `lem:sum-squares`:
  `sum_squares_estimate_core`, `sum_squares_estimate_giant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16242

open Filter MeasureTheory PaperLib.SimpleGraph SimpleGraph TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

/-! ### Private analytic, measurability, and partition helpers -/

section Helpers

private lemma prob_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma unit_mul_le_one {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)

private lemma integrable_of_nonneg_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)

private lemma integral_le_one_of_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hi : Integrable f μ) (hf1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ ≤ 1 :=
  (integral_mono hi (integrable_const 1) hf1).trans_eq (by simp)

private lemma measurable_card_finset {Ω V : Type*} [MeasurableSpace Ω] [Finite V]
    (S : Ω → Finset V) (hS : ∀ v : V, MeasurableSet {ω : Ω | v ∈ S ω}) :
    Measurable (fun ω ↦ ((S ω).card : ℝ)) := by
  classical
  have := Fintype.ofFinite V
  have hsum : (fun ω ↦ ((S ω).card : ℝ)) =
      fun ω ↦ ∑ v : V, {ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω := by
    ext ω
    have h1 : ∀ v : V, {ω' : Ω | v ∈ S ω'}.indicator (1 : Ω → ℝ) ω =
        if v ∈ S ω then 1 else 0 := fun v ↦ by by_cases hv : v ∈ S ω <;> simp [hv]
    simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, nsmul_eq_mul, mul_one]
  rw [hsum]
  exact Finset.measurable_sum _ fun v _ ↦ measurable_const.indicator (hS v)

private lemma limsup_nonneg_of_nonneg {u : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (huM : ∃ M, ∀ n, u n ≤ M) :
    0 ≤ Filter.limsup u atTop :=
  le_limsup_of_frequently_le (f := (atTop : Filter ℕ)) (u := u)
    (Frequently.of_forall hu0)
    (let ⟨M, hM⟩ := huM; ⟨M, eventually_map.mpr (Eventually.of_forall hM)⟩)

private lemma limsup_le_limsup_of_bounds {u v : ℕ → ℝ} (huv : ∀ᶠ n in atTop, u n ≤ v n)
    (hu0 : ∀ n, 0 ≤ u n) (hvM : ∃ M, ∀ n, v n ≤ M) :
    Filter.limsup u atTop ≤ Filter.limsup v atTop :=
  Filter.limsup_le_limsup (f := (atTop : Filter ℕ)) (u := u) (v := v) huv
    ⟨(0 : ℝ), fun _ ha ↦ by
      obtain ⟨k, hk⟩ := (eventually_map.mp ha).exists
      exact (hu0 k).trans hk⟩
    (let ⟨M, hM⟩ := hvM; ⟨M, eventually_map.mpr (Eventually.of_forall hM)⟩)

private lemma limsup_const_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {u : ℕ → ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (huM : ∃ M, ∀ n, u n ≤ M) :
    Filter.limsup (fun n ↦ c * u n) atTop = c * Filter.limsup u atTop := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · obtain ⟨M, hM⟩ := huM
    have hbdd_u : BddBelow {a : ℝ | ∀ᶠ n in atTop, u n ≤ a} :=
      ⟨0, fun _ ha ↦ let ⟨n, hn⟩ := ha.exists; (hu0 n).trans hn⟩
    have hne_u : {a : ℝ | ∀ᶠ n in atTop, u n ≤ a}.Nonempty := ⟨M, Eventually.of_forall hM⟩
    have hbdd_cu : BddBelow {a : ℝ | ∀ᶠ n in atTop, c * u n ≤ a} :=
      ⟨0, fun _ ha ↦ let ⟨n, hn⟩ := ha.exists; (mul_nonneg hpos.le (hu0 n)).trans hn⟩
    have hne_cu : {a : ℝ | ∀ᶠ n in atTop, c * u n ≤ a}.Nonempty :=
      ⟨c * M, Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left (hM n) hpos.le⟩
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine le_antisymm ?_ ?_
    · refine (inv_mul_le_iff₀ hpos).mp (le_csInf hne_u fun _ ha ↦ (inv_mul_le_iff₀ hpos).mpr ?_)
      exact csInf_le hbdd_cu (ha.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn hpos.le)
    · refine le_csInf hne_cu fun _ ha ↦ ?_
      rw [← le_div_iff₀' hpos]
      exact csInf_le hbdd_u (ha.mono fun _ hn ↦ (le_div_iff₀' hpos).mpr (by linarith))

private lemma limsup_eq_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (huM : ∃ M, ∀ n, u n ≤ M)
    (hv0 : ∀ n, 0 ≤ v n) (hvM : ∃ M, ∀ n, v n ≤ M)
    (hsub : Tendsto (fun n ↦ u n - v n) atTop (nhds 0)) :
    Filter.limsup u atTop = Filter.limsup v atTop := by
  have hle_of : ∀ {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hMf : ∃ M, ∀ n, f n ≤ M)
      (hg0 : ∀ n, 0 ≤ g n) (hMg : ∃ M, ∀ n, g n ≤ M),
      Tendsto (fun n ↦ f n - g n) atTop (nhds 0) →
      Filter.limsup f atTop ≤ Filter.limsup g atTop := by
    intro f g hf0 ⟨_, _⟩ hg0 ⟨Mg, hMg⟩ hfg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, f n ≤ g n + ε := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfg ε hε
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_sub_lt_iff] at h1
      linarith [h1.1]
    have hbdd_g : BddBelow {a : ℝ | ∀ᶠ n in atTop, g n ≤ a} :=
      ⟨0, fun _ ha ↦ let ⟨n, hn⟩ := ha.exists; (hg0 n).trans hn⟩
    have hne_g : {a : ℝ | ∀ᶠ n in atTop, g n ≤ a}.Nonempty := ⟨Mg, Eventually.of_forall hMg⟩
    have hbdd_f : BddBelow {a : ℝ | ∀ᶠ n in atTop, f n ≤ a} :=
      ⟨0, fun _ ha ↦ let ⟨n, hn⟩ := ha.exists; (hf0 n).trans hn⟩
    rw [Filter.limsup_eq, Filter.limsup_eq, ← sub_le_iff_le_add]
    refine le_csInf hne_g fun _ ha ↦ ?_
    rw [sub_le_iff_le_add]
    exact csInf_le hbdd_f ((hev.and ha).mono fun _ ⟨h1, h2⟩ ↦ by linarith)
  exact le_antisymm (hle_of hu0 huM hv0 hvM hsub)
    (hle_of hv0 hvM hu0 huM (by simpa using hsub.neg))

private lemma limsup_add_tendsto_zero {u w : ℕ → ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (huM : ∃ M, ∀ n, u n ≤ M)
    (hw0 : ∀ n, 0 ≤ w n) (hwM : ∃ M, ∀ n, w n ≤ M)
    (hw : Tendsto w atTop (nhds 0)) :
    Filter.limsup (fun n ↦ u n + w n) atTop = Filter.limsup u atTop :=
  limsup_eq_of_tendsto_sub_zero (u := fun n ↦ u n + w n) (v := u)
    (fun n ↦ add_nonneg (hu0 n) (hw0 n))
    (let ⟨Mu, hMu⟩ := huM; let ⟨Mw, hMw⟩ := hwM; ⟨Mu + Mw, fun n ↦ add_le_add (hMu n) (hMw n)⟩)
    hu0 huM (by simpa [add_sub_cancel_left] using hw)

private lemma isSmallOProb_of_tendsto_integral_nonneg
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P_prob : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P_prob n)]
    (X : ℕ → ∀ n, Ω n → ℝ)
    (hX_nonneg : ∀ R n ω, 0 ≤ X R n ω) (hX_le_one : ∀ R n ω, X R n ω ≤ 1)
    (hX_int : ∀ R n, Integrable (X R n) (P_prob n))
    (hlim : Tendsto (fun R ↦ Filter.limsup (fun n ↦ ∫ ω, X R n ω ∂(P_prob n)) atTop)
      atTop (nhds 0)) :
    IsSmallOProb P_prob X := by
  rw [isSmallOProb_def]
  intro ε hε
  have hmarkov : ∀ R n, (P_prob n).real {ω | ε < |X R n ω|} ≤ ε⁻¹ * ∫ ω, X R n ω ∂(P_prob n) := by
    intro R n
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hX_nonneg R n))
      (hX_int R n) ε
    rw [← le_div_iff₀' hε, div_eq_inv_mul] at hm
    refine (measureReal_mono fun ω hω ↦ ?_).trans hm
    simp only [Set.mem_ofPred_eq, abs_of_nonneg (hX_nonneg R n ω)] at hω ⊢
    exact hω.le
  have hint_nonneg : ∀ R n, 0 ≤ ∫ ω, X R n ω ∂(P_prob n) :=
    fun R n ↦ integral_nonneg (hX_nonneg R n)
  have hint_le_one : ∀ R n, ∫ ω, X R n ω ∂(P_prob n) ≤ 1 :=
    fun R n ↦ integral_le_one_of_le_one (hX_int R n) (hX_le_one R n)
  have hlimsup_le : ∀ R,
      Filter.limsup (fun n ↦ (P_prob n).real {ω | ε < |X R n ω|}) atTop ≤
      ε⁻¹ * Filter.limsup (fun n ↦ ∫ ω, X R n ω ∂(P_prob n)) atTop := by
    intro R
    rw [← limsup_const_mul_of_nonneg (inv_nonneg.mpr hε.le) (hint_nonneg R) ⟨1, hint_le_one R⟩]
    exact limsup_le_limsup_of_bounds (Eventually.of_forall (hmarkov R)) (fun _ ↦ measureReal_nonneg)
      ⟨ε⁻¹ * 1, fun n ↦ mul_le_mul_of_nonneg_left (hint_le_one R n) (inv_nonneg.mpr hε.le)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hlim.const_mul ε⁻¹)
    (fun _ ↦ limsup_nonneg_of_nonneg (fun _ ↦ measureReal_nonneg)
      ⟨1, fun n ↦ prob_le_one (P_prob n) _⟩) hlimsup_le

private lemma measurable_corePartition_crossBlockPairs
    {M : Type u} {Ω : Type*} {V : Type} [MeasurableSpace Ω] [Fintype V]
    {G : Ω → SimpleGraph V} {m : Ω → V → M}
    {P : VertexProperty.{u, 0} M} (R : ℕ)
    (hmeas_cas : ∀ v : V, MeasurableSet {ω | v ∈ cascadeFinset P (G ω) (m ω) R})
    (hmeas_core : ∀ v : V, MeasurableSet {ω | v ∈ survivingCoreFinset P (G ω) (m ω)}) :
    Measurable fun ω ↦
      (crossBlockPairs (corePartition P (G ω) (m ω)) (cascadeFinset P (G ω) (m ω) R) : ℝ) := by
  classical
  have heq : (fun ω ↦
      (crossBlockPairs (corePartition P (G ω) (m ω)) (cascadeFinset P (G ω) (m ω) R) : ℝ)) =
      fun ω ↦ ((cascadeFinset P (G ω) (m ω) R).card : ℝ) ^ 2 -
        (((survivingCoreFinset P (G ω) (m ω)).card : ℝ) ^ 2 +
          ((cascadeFinset P (G ω) (m ω) R \ survivingCoreFinset P (G ω) (m ω)).card : ℝ)) := by
    ext ω
    have hid : (crossBlockPairs (corePartition P (G ω) (m ω)) (cascadeFinset P (G ω) (m ω) R) : ℝ) +
        (((survivingCoreFinset P (G ω) (m ω)).card : ℝ) ^ 2 +
          ((cascadeFinset P (G ω) (m ω) R \ survivingCoreFinset P (G ω) (m ω)).card : ℝ)) =
        ((cascadeFinset P (G ω) (m ω) R).card : ℝ) ^ 2 := by
      have hnat := crossBlockPairs_corePartition_eq P (G ω) (m ω) R
      rw [← Finset.card_sdiff_of_subset
        (survivingCoreFinset_subset_cascadeFinset P (G ω) (m ω) R)] at hnat
      exact_mod_cast hnat
    linarith
  rw [heq]
  have hD := measurable_card_finset (fun ω ↦ cascadeFinset P (G ω) (m ω) R \
    survivingCoreFinset P (G ω) (m ω)) fun v ↦ by
    have hs : {ω | v ∈ cascadeFinset P (G ω) (m ω) R \ survivingCoreFinset P (G ω) (m ω)} =
        {ω | v ∈ cascadeFinset P (G ω) (m ω) R} \ {ω | v ∈ survivingCoreFinset P (G ω) (m ω)} := by
      ext ω; simp
    rw [hs]; exact (hmeas_cas v).diff (hmeas_core v)
  exact ((measurable_card_finset _ hmeas_cas).pow_const 2).sub
    (((measurable_card_finset _ hmeas_core).pow_const 2).add hD)

private lemma measurable_componentPartition_crossBlockPairs
    {M : Type u} {Ω : Type*} {V : Type} [MeasurableSpace Ω] [Fintype V]
    {G : Ω → SimpleGraph V} {m : Ω → V → M}
    {P : VertexProperty.{u, 0} M} (R : ℕ)
    (hmeas_cas : ∀ v : V, MeasurableSet {ω | v ∈ cascadeFinset P (G ω) (m ω) R})
    (hmeas_core : ∀ v : V, MeasurableSet {ω | v ∈ survivingCoreFinset P (G ω) (m ω)})
    (hmeas_comp : ∀ i (v : V), MeasurableSet {ω | v ∈ survivingComponent P (G ω) (m ω) i}) :
    Measurable fun ω ↦
      (crossBlockPairs (componentPartition P (G ω) (m ω))
        (cascadeFinset P (G ω) (m ω) R) : ℝ) := by
  classical
  have heq : (fun ω ↦
      (crossBlockPairs (componentPartition P (G ω) (m ω))
        (cascadeFinset P (G ω) (m ω) R) : ℝ)) =
      fun ω ↦ ((cascadeFinset P (G ω) (m ω) R).card : ℝ) ^ 2 -
        ((∑ i ∈ Finset.Icc 1 (Fintype.card V),
          ((survivingComponent P (G ω) (m ω) i).card : ℝ) ^ 2) +
          ((cascadeFinset P (G ω) (m ω) R \ survivingCoreFinset P (G ω) (m ω)).card : ℝ)) := by
    ext ω
    have hid : (crossBlockPairs (componentPartition P (G ω) (m ω))
          (cascadeFinset P (G ω) (m ω) R) : ℝ) +
        ((∑ i ∈ Finset.Icc 1 (Fintype.card V),
          ((survivingComponent P (G ω) (m ω) i).card : ℝ) ^ 2) +
          ((cascadeFinset P (G ω) (m ω) R \ survivingCoreFinset P (G ω) (m ω)).card : ℝ)) =
        ((cascadeFinset P (G ω) (m ω) R).card : ℝ) ^ 2 := by
      have hnat := crossBlockPairs_componentPartition_eq P (G ω) (m ω) R
      rw [← Finset.card_sdiff_of_subset
        (survivingCoreFinset_subset_cascadeFinset P (G ω) (m ω) R)] at hnat
      exact_mod_cast hnat
    linarith
  rw [heq]
  have hsum_c : Measurable fun ω ↦
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), ((survivingComponent P (G ω) (m ω) i).card : ℝ) ^ 2 :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_card_finset _ (hmeas_comp i)).pow_const 2
  have hD := measurable_card_finset (fun ω ↦ cascadeFinset P (G ω) (m ω) R \
    survivingCoreFinset P (G ω) (m ω)) fun v ↦ by
    have hs : {ω | v ∈ cascadeFinset P (G ω) (m ω) R \ survivingCoreFinset P (G ω) (m ω)} =
        {ω | v ∈ cascadeFinset P (G ω) (m ω) R} \ {ω | v ∈ survivingCoreFinset P (G ω) (m ω)} := by
      ext ω; simp
    rw [hs]; exact (hmeas_cas v).diff (hmeas_core v)
  exact ((measurable_card_finset _ hmeas_cas).pow_const 2).sub (hsum_c.add hD)

end Helpers

/-! ### Theorem 2.2: Universal upper bound -/

section MainTheorems

variable {M : Type u} [MetricSpace M]

/-- **Theorem 2.2 (`thm:upper-bound`, Universal upper bound)**: Under Assumption 2.1, for every
`\varepsilon > 0`,
`\lim_{n \to \infty} \mathbb{P}(|\mathcal{CS}_{P, n}| / n \ge \eta + \varepsilon) = 0`. -/
theorem universal_upper_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦ (P_prob n).real
        {ω | limSurvivalProb μ P hP + ε ≤
          ((survivingCoreFinset P (G n ω) (m n ω)).card : ℝ) / (n : ℝ)})
      atTop (nhds 0) := by
  obtain ⟨hmlwc_conv, hmlwc_cont⟩ := assumptionMLWC_iff.mp hmlwc
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (tendsto_survivalProb μ P hP) (ε / 2) hε2
  have hηR : survivalProb μ P hP R ≤ limSurvivalProb μ P hP + ε / 2 := by
    have hR0 := hR R le_rfl; rw [Real.dist_eq, abs_sub_lt_iff] at hR0; linarith [hR0.1]
  have hport := hmlwc_conv.tendsto_measure_real_of_null_frontier
    (hmlwc_cont R).1 (hmlwc_cont R).2 hε2
  have hev_le : ∀ᶠ n in atTop,
      (P_prob n).real {ω | limSurvivalProb μ P hP + ε ≤
        ((survivingCoreFinset P (G n ω) (m n ω)).card : ℝ) / (n : ℝ)} ≤
      (P_prob n).real {ω | ε / 2 ≤
        |(empiricalMarkedMeasure (G n ω) (m n ω) :
          Measure (MarkedRootedGraphClass M)).real (survivalEvent P hP R) -
          survivalProb μ P hP R|} := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ measureReal_mono fun ω hω ↦ ?_⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcore_le : ((survivingCoreFinset P (G n ω) (m n ω)).card : ℝ) / (n : ℝ) ≤
        ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (survivingCoreFinset_subset_cascadeFinset _ _ _ _)))
        (Nat.cast_nonneg _)
    have hemp : ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) =
        (empiricalMarkedMeasure (G n ω) (m n ω) :
          Measure (MarkedRootedGraphClass M)).real (survivalEvent P hP R) := by
      rw [empiricalMarkedMeasure_real_survivalEvent, hcard n hn]
    exact (show ε / 2 ≤ _ by linarith).trans (le_abs_self _)
  simp_rw [survivalProb_def] at hev_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hport
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le

/-! ### Lemma 3.2: Equivalent form of almost-locality -/

private theorem equivalent_almost_locality_of_partition
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (hη_pos : 0 < limSurvivalProb μ P hP)
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (B : ∀ n, Ω n → BlockPartition (V n))
    (hB_core : ∀ n ω, (B n ω).core ⊆ survivingCoreFinset P (G n ω) (m n ω))
    (hB_D_meas : ∀ R n, Measurable fun ω ↦
      (discrepancyCount (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ))
    (hB_M_meas : ∀ R n, Measurable fun ω ↦
      (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ)) :
    Tendsto
      (fun R ↦ Filter.limsup
        (fun n ↦ (∫ ω, (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ)
          ∂(P_prob n)) / (n : ℝ) ^ 2)
        atTop)
      atTop (nhds 0) ↔
    Tendsto
      (fun R ↦ Filter.limsup
        (fun n ↦ (∫ ω, (discrepancyCount (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ)
          ∂(P_prob n)) / (n : ℝ))
        atTop)
      atTop (nhds 0) := by
  obtain ⟨hmlwc_conv, hmlwc_cont⟩ := assumptionMLWC_iff.mp hmlwc
  let X : ℕ → ∀ n, Ω n → ℝ := fun R n ω ↦
    ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (Fintype.card (V n) : ℝ)
  let Y : ℕ → ∀ n, Ω n → ℝ := fun R n ω ↦
    (discrepancyCount (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (Fintype.card (V n) : ℝ)
  let M_norm : ℕ → ∀ n, Ω n → ℝ := fun R n ω ↦
    (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) /
      ((Fintype.card (V n) : ℝ) ^ 2)
  have hX_bnd : ∀ R n ω, 0 ≤ X R n ω ∧ X R n ω ≤ 1 := fun R n ω ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
        (Nat.cast_le.mpr (Finset.card_le_univ _))⟩
  have hY_bnd : ∀ R n ω, 0 ≤ Y R n ω ∧ Y R n ω ≤ 1 := fun R n ω ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
        (Nat.cast_le.mpr (discrepancyCount_le_card (B n ω) _))⟩
  have hM_bnd : ∀ R n ω, 0 ≤ M_norm R n ω ∧ M_norm R n ω ≤ 1 := by
    intro R n ω
    have hV2 : (0 : ℝ) < (Fintype.card (V n) : ℝ) ^ 2 := by
      have : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr Fintype.card_pos; positivity
    refine ⟨div_nonneg (Nat.cast_nonneg _) hV2.le, (div_le_one hV2).mpr ?_⟩
    have hle_A := crossBlockPairs_le_sq (B n ω)
      (Finset.Subset.trans (hB_core n ω) (survivingCoreFinset_subset_cascadeFinset _ _ _ R))
    have hle_V : (cascadeFinset P (G n ω) (m n ω) R).card ^ 2 ≤ Fintype.card (V n) ^ 2 :=
      Nat.pow_le_pow_left (Finset.card_le_univ _) 2
    exact_mod_cast le_trans hle_A hle_V
  have hX_int : ∀ R n, Integrable (X R n) (P_prob n) := fun R n ↦
    integrable_of_nonneg_le_one ((measurable_card_finset _ (hmeas_cas n R)).div_const _)
      (fun ω ↦ (hX_bnd R n ω).1) (fun ω ↦ (hX_bnd R n ω).2)
  have hY_int : ∀ R n, Integrable (Y R n) (P_prob n) := fun R n ↦
    integrable_of_nonneg_le_one ((hB_D_meas R n).div_const _)
      (fun ω ↦ (hY_bnd R n ω).1) (fun ω ↦ (hY_bnd R n ω).2)
  have hM_int : ∀ R n, Integrable (M_norm R n) (P_prob n) := fun R n ↦
    integrable_of_nonneg_le_one ((hB_M_meas R n).div_const _)
      (fun ω ↦ (hM_bnd R n ω).1) (fun ω ↦ (hM_bnd R n ω).2)
  have hXY_int : ∀ R n, Integrable (fun ω ↦ X R n ω * Y R n ω) (P_prob n) := fun R n ↦
    integrable_of_nonneg_le_one
      (((measurable_card_finset _ (hmeas_cas n R)).div_const _).mul ((hB_D_meas R n).div_const _))
      (fun ω ↦ mul_nonneg (hX_bnd R n ω).1 (hY_bnd R n ω).1)
      (fun ω ↦ unit_mul_le_one (hX_bnd R n ω).2 (hY_bnd R n ω).1 (hY_bnd R n ω).2)
  have hR_sandwich : ∀ R : ℕ,
      survivalProb μ P hP R * Filter.limsup (fun n ↦ ∫ ω, Y R n ω ∂(P_prob n)) atTop ≤
        Filter.limsup (fun n ↦ ∫ ω, M_norm R n ω ∂(P_prob n)) atTop ∧
      Filter.limsup (fun n ↦ ∫ ω, M_norm R n ω ∂(P_prob n)) atTop ≤
        2 * survivalProb μ P hP R * Filter.limsup (fun n ↦ ∫ ω, Y R n ω ∂(P_prob n)) atTop := by
    intro R
    let ηR := survivalProb μ P hP R
    have hηR_nonneg : 0 ≤ ηR := survivalProb_nonneg μ P hP R
    have hηR_le_one : ηR ≤ 1 := survivalProb_le_one μ P hP R
    have hL1 : Tendsto (fun n ↦ ∫ ω, |X R n ω - ηR| ∂(P_prob n)) atTop (nhds 0) :=
      tendsto_real_integral_of_tendsto_in_prob_bounded P_prob (fun n ω ↦ |X R n ω - ηR|)
        (fun n ↦ continuous_abs.measurable.comp
          (((measurable_card_finset _ (hmeas_cas n R)).div_const _).sub measurable_const))
        zero_le_one
        (fun n ω ↦ ⟨abs_nonneg _, abs_le.mpr
          ⟨by linarith [(hX_bnd R n ω).1], by linarith [(hX_bnd R n ω).2]⟩⟩)
        0 fun ε hε ↦ by
          have h := hmlwc_conv.tendsto_measure_real_of_null_frontier
            (hmlwc_cont R).1 (hmlwc_cont R).2 hε
          dsimp only [ηR]
          rw [survivalProb_def]
          simpa only [sub_zero, abs_abs, empiricalMarkedMeasure_real_survivalEvent] using h
    have hXY_diff : Tendsto
        (fun n ↦ ∫ ω, X R n ω * Y R n ω ∂(P_prob n) - ηR * ∫ ω, Y R n ω ∂(P_prob n))
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL1 ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hN1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hN1
      rw [Real.dist_eq, sub_zero]
      have hlin : ∫ ω, X R n ω * Y R n ω ∂(P_prob n) - ηR * ∫ ω, Y R n ω ∂(P_prob n) =
          ∫ ω, (X R n ω - ηR) * Y R n ω ∂(P_prob n) := by
        rw [← integral_const_mul, ← integral_sub (hXY_int R n) ((hY_int R n).const_mul ηR)]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
      have hint_prod : Integrable (fun ω ↦ |(X R n ω - ηR) * Y R n ω|) (P_prob n) := by
        refine (((hXY_int R n).sub ((hY_int R n).const_mul ηR)).abs).congr
          (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [sub_mul]
      calc |∫ ω, X R n ω * Y R n ω ∂(P_prob n) - ηR * ∫ ω, Y R n ω ∂(P_prob n)|
        _ ≤ ∫ ω, |(X R n ω - ηR) * Y R n ω| ∂(P_prob n) := by
            rw [hlin]; exact abs_integral_le_integral_abs
        _ ≤ ∫ ω, |X R n ω - ηR| ∂(P_prob n) :=
            integral_mono hint_prod ((hX_int R n).sub (integrable_const ηR)).abs fun ω ↦ by
              rw [abs_mul, abs_of_nonneg (hY_bnd R n ω).1]
              exact mul_le_of_le_one_right (abs_nonneg _) (hY_bnd R n ω).2
        _ < ε := hN1
    have hpt_est : ∀ n ω,
        X R n ω * Y R n ω - 1 / (Fintype.card (V n) : ℝ) ≤ M_norm R n ω ∧
        M_norm R n ω ≤ 2 * (X R n ω * Y R n ω) := by
      intro n ω
      have hpart := partition_estimate (B n ω)
        (Finset.Subset.trans (hB_core n ω) (survivingCoreFinset_subset_cascadeFinset _ _ _ R))
      have hV : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr Fintype.card_pos
      have hV2 : (0 : ℝ) < (Fintype.card (V n) : ℝ) ^ 2 := by positivity
      have hp1 : ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) *
          (discrepancyCount (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) -
          (Fintype.card (V n) : ℝ) ≤
          (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) := by
        exact_mod_cast hpart.1
      have hp2 : (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) ≤
          2 * ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) *
            (discrepancyCount (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) := by
        exact_mod_cast hpart.2
      refine ⟨?_, ?_⟩
      · have hdiv := div_le_div_of_nonneg_right hp1 hV2.le
        have hrew : (((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) *
            (discrepancyCount (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) -
            (Fintype.card (V n) : ℝ)) / (Fintype.card (V n) : ℝ) ^ 2 =
            X R n ω * Y R n ω - 1 / (Fintype.card (V n) : ℝ) := by
          dsimp only [X, Y]; field_simp [hV.ne']
        rwa [hrew] at hdiv
      · have hdiv := div_le_div_of_nonneg_right hp2 hV2.le
        have hrew : (2 * ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) *
            (discrepancyCount (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ)) /
            (Fintype.card (V n) : ℝ) ^ 2 = 2 * (X R n ω * Y R n ω) := by
          dsimp only [X, Y]; field_simp [hV.ne']
        rwa [hrew] at hdiv
    have hint_est : ∀ n,
        (∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - 1 / (Fintype.card (V n) : ℝ) ≤
          ∫ ω, M_norm R n ω ∂(P_prob n) ∧
        ∫ ω, M_norm R n ω ∂(P_prob n) ≤ 2 * ∫ ω, X R n ω * Y R n ω ∂(P_prob n) := fun n ↦
      ⟨by
        have hsub_i : (∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - 1 / (Fintype.card (V n) : ℝ) =
            ∫ ω, (X R n ω * Y R n ω - 1 / (Fintype.card (V n) : ℝ)) ∂(P_prob n) := by
          rw [integral_sub (hXY_int R n) (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
        rw [hsub_i]
        exact integral_mono ((hXY_int R n).sub (integrable_const _)) (hM_int R n)
          fun ω ↦ (hpt_est n ω).1,
      by
        rw [← integral_const_mul]
        exact integral_mono (hM_int R n) ((hXY_int R n).const_mul 2) fun ω ↦ (hpt_est n ω).2⟩
    have hinv_tendsto : Tendsto (fun n ↦ 1 / (Fintype.card (V n) : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.congr'
        (eventually_atTop.mpr ⟨1, fun n hn ↦ by dsimp only; rw [hcard n hn]⟩)
    have hY_int_bnd : ∀ n, 0 ≤ ∫ ω, Y R n ω ∂(P_prob n) ∧ ∫ ω, Y R n ω ∂(P_prob n) ≤ 1 := fun n ↦
      ⟨integral_nonneg fun ω ↦ (hY_bnd R n ω).1,
        integral_le_one_of_le_one (hY_int R n) fun ω ↦ (hY_bnd R n ω).2⟩
    have hM_int_bnd : ∀ n, 0 ≤ ∫ ω, M_norm R n ω ∂(P_prob n) ∧ ∫ ω, M_norm R n ω ∂(P_prob n) ≤ 1 :=
      fun n ↦ ⟨integral_nonneg fun ω ↦ (hM_bnd R n ω).1,
        integral_le_one_of_le_one (hM_int R n) fun ω ↦ (hM_bnd R n ω).2⟩
    have hXY_int_bnd : ∀ n, 0 ≤ ∫ ω, X R n ω * Y R n ω ∂(P_prob n) ∧
        ∫ ω, X R n ω * Y R n ω ∂(P_prob n) ≤ 1 := fun n ↦
      ⟨integral_nonneg fun ω ↦ mul_nonneg (hX_bnd R n ω).1 (hY_bnd R n ω).1,
        integral_le_one_of_le_one (hXY_int R n) fun ω ↦
          unit_mul_le_one (hX_bnd R n ω).2 (hY_bnd R n ω).1 (hY_bnd R n ω).2⟩
    have hlow_eq : Filter.limsup (fun n ↦
        max 0 ((∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - 1 / (Fintype.card (V n) : ℝ))) atTop =
        ηR * Filter.limsup (fun n ↦ ∫ ω, Y R n ω ∂(P_prob n)) atTop := by
      rw [← limsup_const_mul_of_nonneg (survivalProb_nonneg μ P hP R)
        (fun n ↦ (hY_int_bnd n).1) ⟨1, fun n ↦ (hY_int_bnd n).2⟩]
      refine limsup_eq_of_tendsto_sub_zero (fun _ ↦ le_max_left _ _)
        ⟨1, fun n ↦ max_le zero_le_one (by linarith [(hXY_int_bnd n).2,
          show (0 : ℝ) ≤ 1 / (Fintype.card (V n) : ℝ) by positivity])⟩
        (fun n ↦ mul_nonneg (survivalProb_nonneg μ P hP R) (hY_int_bnd n).1)
        ⟨1, fun n ↦ unit_mul_le_one (survivalProb_le_one μ P hP R)
          (hY_int_bnd n).1 (hY_int_bnd n).2⟩ ?_
      have hdiff_max : Tendsto (fun n ↦
          max 0 ((∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - 1 / (Fintype.card (V n) : ℝ)) -
            ((∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - 1 / (Fintype.card (V n) : ℝ))) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_tendsto
          (fun _ ↦ by simp) fun n ↦ by
            have := (hXY_int_bnd n).1
            rcases le_total 0 ((∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - 1 / (Fintype.card (V n) : ℝ))
              with h1 | h2
            · rw [max_eq_right h1, sub_self]; positivity
            · rw [max_eq_left h2]; linarith
      have hcomb : (fun n ↦
          max 0 ((∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - 1 / (Fintype.card (V n) : ℝ)) -
            ηR * ∫ ω, Y R n ω ∂(P_prob n)) =
          fun n ↦ (max 0 ((∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - 1 / (Fintype.card (V n) : ℝ)) -
            ((∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - 1 / (Fintype.card (V n) : ℝ))) +
            ((∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - ηR * ∫ ω, Y R n ω ∂(P_prob n)) -
            1 / (Fintype.card (V n) : ℝ) := by ext n; ring
      rw [hcomb]; simpa using (hdiff_max.add hXY_diff).sub hinv_tendsto
    have hhi_eq : Filter.limsup (fun n ↦ 2 * ∫ ω, X R n ω * Y R n ω ∂(P_prob n)) atTop =
        2 * ηR * Filter.limsup (fun n ↦ ∫ ω, Y R n ω ∂(P_prob n)) atTop := by
      have h2η : 0 ≤ 2 * ηR := mul_nonneg (by norm_num) (survivalProb_nonneg μ P hP R)
      rw [← limsup_const_mul_of_nonneg h2η
        (fun n ↦ (hY_int_bnd n).1) ⟨1, fun n ↦ (hY_int_bnd n).2⟩]
      refine limsup_eq_of_tendsto_sub_zero
        (fun n ↦ mul_nonneg (by norm_num) (hXY_int_bnd n).1)
        ⟨2, fun n ↦ by linarith [(hXY_int_bnd n).2]⟩
        (fun n ↦ mul_nonneg h2η (hY_int_bnd n).1)
        ⟨2, fun n ↦ by
          have := unit_mul_le_one (survivalProb_le_one μ P hP R) (hY_int_bnd n).1 (hY_int_bnd n).2
          linarith⟩ ?_
      have hcomb : (fun n ↦ 2 * ∫ ω, X R n ω * Y R n ω ∂(P_prob n) -
          2 * ηR * ∫ ω, Y R n ω ∂(P_prob n)) =
          fun n ↦ 2 * ((∫ ω, X R n ω * Y R n ω ∂(P_prob n)) - ηR * ∫ ω, Y R n ω ∂(P_prob n)) := by
        ext n; ring
      rw [hcomb]; simpa only [mul_zero] using hXY_diff.const_mul 2
    exact ⟨by
      rw [← hlow_eq]
      exact limsup_le_limsup_of_bounds
        (Eventually.of_forall fun n ↦ max_le (hM_int_bnd n).1 (hint_est n).1)
        (fun _ ↦ le_max_left _ _) ⟨1, fun n ↦ (hM_int_bnd n).2⟩,
    by
      rw [← hhi_eq]
      exact limsup_le_limsup_of_bounds (Eventually.of_forall fun n ↦ (hint_est n).2)
        (fun n ↦ (hM_int_bnd n).1) ⟨2, fun n ↦ by linarith [(hXY_int_bnd n).2]⟩⟩
  have hM_congr : ∀ R,
      Filter.limsup (fun n ↦ (∫ ω, (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ)
        ∂(P_prob n)) / (n : ℝ) ^ 2) atTop =
      Filter.limsup (fun n ↦ ∫ ω, M_norm R n ω ∂(P_prob n)) atTop := fun R ↦
    Filter.limsup_congr (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only [M_norm]; rw [integral_div, hcard n hn]⟩)
  have hY_congr : ∀ R,
      Filter.limsup (fun n ↦
        (∫ ω, (discrepancyCount (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ)
          ∂(P_prob n)) / (n : ℝ)) atTop =
      Filter.limsup (fun n ↦ ∫ ω, Y R n ω ∂(P_prob n)) atTop := fun R ↦
    Filter.limsup_congr (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only [Y]; rw [integral_div, hcard n hn]⟩)
  simp_rw [hM_congr, hY_congr]
  let a : ℕ → ℝ := fun R ↦ Filter.limsup (fun n ↦ ∫ ω, Y R n ω ∂(P_prob n)) atTop
  let b : ℕ → ℝ := fun R ↦ Filter.limsup (fun n ↦ ∫ ω, M_norm R n ω ∂(P_prob n)) atTop
  have ha0 : ∀ R, 0 ≤ a R := fun R ↦ limsup_nonneg_of_nonneg
    (fun n ↦ integral_nonneg fun ω ↦ (hY_bnd R n ω).1)
    ⟨1, fun n ↦ integral_le_one_of_le_one (hY_int R n) fun ω ↦ (hY_bnd R n ω).2⟩
  have hb0 : ∀ R, 0 ≤ b R := fun R ↦ limsup_nonneg_of_nonneg
    (fun n ↦ integral_nonneg fun ω ↦ (hM_bnd R n ω).1)
    ⟨1, fun n ↦ integral_le_one_of_le_one (hM_int R n) fun ω ↦ (hM_bnd R n ω).2⟩
  refine ⟨fun hb_lim ↦ ?_, fun ha_lim ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hb_lim.const_mul (limSurvivalProb μ P hP)⁻¹) ha0 fun R ↦ ?_
    rw [inv_mul_eq_div, le_div_iff₀' hη_pos]
    exact (mul_le_mul_of_nonneg_right (limSurvivalProb_le_survivalProb μ P hP R) (ha0 R)).trans
      (hR_sandwich R).1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ha_lim.const_mul 2) hb0 fun R ↦ ?_
    calc b R ≤ 2 * survivalProb μ P hP R * a R := (hR_sandwich R).2
      _ ≤ 2 * 1 * a R := by
          gcongr
          · exact ha0 R
          · exact survivalProb_le_one μ P hP R
      _ = 2 * a R := by ring

/-- **Lemma 3.2 (`lem:equivalence`, Core partition)**: When `\eta > 0`, the limiting normalized
expected cross-block pair count
`\lim_{R \to \infty} \limsup_{n \to \infty} \mathbb{E}[M_{\mathcal{B}_{\mathrm{core}}}(R)] / n^2`
vanishes if and only if Condition 2.3 holds. -/
theorem equivalent_almost_locality_core
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (hη_pos : 0 < limSurvivalProb μ P hP)
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (hmeas_core : ∀ n (v : V n), MeasurableSet {ω | v ∈ survivingCoreFinset P (G n ω) (m n ω)}) :
    Tendsto
      (fun R ↦ Filter.limsup
        (fun n ↦ (∫ ω, (crossBlockPairs (corePartition P (G n ω) (m n ω))
          (cascadeFinset P (G n ω) (m n ω) R) : ℝ) ∂(P_prob n)) / (n : ℝ) ^ 2)
        atTop)
      atTop (nhds 0) ↔
    ConditionCore P_prob G m P := by
  classical
  have heq := equivalent_almost_locality_of_partition hcard hmlwc hη_pos hmeas_cas
    (fun n ω ↦ corePartition P (G n ω) (m n ω)) (fun _ _ ↦ by simp)
    (fun R n ↦ by
      simp_rw [discrepancyCount_corePartition_eq_sub,
        ← Finset.card_sdiff_of_subset (survivingCoreFinset_subset_cascadeFinset _ _ _ R)]
      exact measurable_card_finset _ fun v ↦ by
        have hs : {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R \
            survivingCoreFinset P (G n ω) (m n ω)} =
            {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R} \
              {ω | v ∈ survivingCoreFinset P (G n ω) (m n ω)} := by ext ω; simp
        rw [hs]; exact (hmeas_cas n R v).diff (hmeas_core n v))
    (fun R n ↦ measurable_corePartition_crossBlockPairs R (hmeas_cas n R) (hmeas_core n))
  have hcore_int := conditionCore_iff_integral (P_prob := P_prob) hcard hmeas_cas hmeas_core
  simp_rw [integral_div] at hcore_int
  exact heq.trans hcore_int.symm

/-- **Lemma 3.2 (`lem:equivalence`, Component partition)**: When `\eta > 0`, the limiting
normalized expected cross-block pair count
`\lim_{R \to \infty} \limsup_{n \to \infty} \mathbb{E}[M_{\mathcal{B}_{\mathrm{comp}}}(R)] / n^2`
vanishes if and only if Condition 2.4 holds. -/
theorem equivalent_almost_locality_giant
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (hη_pos : 0 < limSurvivalProb μ P hP)
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (hmeas_core : ∀ n (v : V n), MeasurableSet {ω | v ∈ survivingCoreFinset P (G n ω) (m n ω)})
    (hmeas_comp : ∀ n i (v : V n),
      MeasurableSet {ω | v ∈ survivingComponent P (G n ω) (m n ω) i}) :
    Tendsto
      (fun R ↦ Filter.limsup
        (fun n ↦ (∫ ω, (crossBlockPairs (componentPartition P (G n ω) (m n ω))
          (cascadeFinset P (G n ω) (m n ω) R) : ℝ) ∂(P_prob n)) / (n : ℝ) ^ 2)
        atTop)
      atTop (nhds 0) ↔
    ConditionGiant P_prob G m P := by
  classical
  have heq := equivalent_almost_locality_of_partition hcard hmlwc hη_pos hmeas_cas
    (fun n ω ↦ componentPartition P (G n ω) (m n ω)) (fun _ _ ↦ by simp)
    (fun R n ↦ by
      simp_rw [discrepancyCount_componentPartition_eq_sub,
        ← Finset.card_sdiff_of_subset (survivingComponent_subset_cascadeFinset _ _ _ 1 R)]
      exact measurable_card_finset _ fun v ↦ by
        have hs : {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R \
            survivingComponent P (G n ω) (m n ω) 1} =
            {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R} \
              {ω | v ∈ survivingComponent P (G n ω) (m n ω) 1} := by ext ω; simp
        rw [hs]; exact (hmeas_cas n R v).diff (hmeas_comp n 1 v))
    (fun R n ↦ measurable_componentPartition_crossBlockPairs R (hmeas_cas n R) (hmeas_core n)
      (hmeas_comp n))
  have hgiant_int := conditionGiant_iff_integral (P_prob := P_prob) hcard hmeas_cas hmeas_comp
  simp_rw [integral_div] at hgiant_int
  exact heq.trans hgiant_int.symm

/-! ### Lemma 3.3: Sum-of-squares block estimate -/

private theorem sum_squares_estimate_of_partition
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (B : ∀ n, Ω n → BlockPartition (V n))
    (hB_core : ∀ n ω, (B n ω).core ⊆ survivingCoreFinset P (G n ω) (m n ω))
    (hB_M_meas : ∀ R n, Measurable fun ω ↦
      (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ))
    (hM_lim : Tendsto
      (fun R ↦ Filter.limsup
        (fun n ↦ (∫ ω, (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ)
          ∂(P_prob n)) / (n : ℝ) ^ 2)
        atTop)
      atTop (nhds 0)) :
    IsSmallOProb P_prob (fun R n ω ↦
      (blockSqSum (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ^ 2 -
        (limSurvivalProb μ P hP) ^ 2) := by
  obtain ⟨hmlwc_conv, hmlwc_cont⟩ := assumptionMLWC_iff.mp hmlwc
  let M_norm : ℕ → ∀ n, Ω n → ℝ := fun R n ω ↦
    (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) /
      ((Fintype.card (V n) : ℝ) ^ 2)
  have hM_nonneg : ∀ R n ω, 0 ≤ M_norm R n ω :=
    fun _ _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hM_le_one : ∀ R n ω, M_norm R n ω ≤ 1 := by
    intro R n ω
    have hV2 : (0 : ℝ) < (Fintype.card (V n) : ℝ) ^ 2 := by
      have : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr Fintype.card_pos; positivity
    rw [div_le_one hV2]
    have hle_A := crossBlockPairs_le_sq (B n ω)
      (Finset.Subset.trans (hB_core n ω) (survivingCoreFinset_subset_cascadeFinset _ _ _ R))
    have hle_V : (cascadeFinset P (G n ω) (m n ω) R).card ^ 2 ≤ Fintype.card (V n) ^ 2 :=
      Nat.pow_le_pow_left (Finset.card_le_univ _) 2
    exact_mod_cast le_trans hle_A hle_V
  have hM_congr : ∀ R,
      Filter.limsup (fun n ↦ (∫ ω, (crossBlockPairs (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ)
        ∂(P_prob n)) / (n : ℝ) ^ 2) atTop =
      Filter.limsup (fun n ↦ ∫ ω, M_norm R n ω ∂(P_prob n)) atTop := fun R ↦
    Filter.limsup_congr (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only [M_norm]; rw [integral_div, hcard n hn]⟩)
  have hM_smallO := isSmallOProb_of_tendsto_integral_nonneg P_prob M_norm hM_nonneg hM_le_one
    (fun R n ↦
      integrable_of_nonneg_le_one ((hB_M_meas R n).div_const _) (hM_nonneg R n) (hM_le_one R n))
    (by simp_rw [← hM_congr]; exact hM_lim)
  rw [isSmallOProb_def] at hM_smallO ⊢
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp ((tendsto_survivalProb μ P hP).pow 2) (ε / 3) hε3
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨R₁', hR₁'⟩ := Metric.tendsto_atTop.mp (hM_smallO (ε / 3) hε3) δ hδ
  refine ⟨max R₁' R₂, fun R hR ↦ ?_⟩
  have hη_sq : |(survivalProb μ P hP R) ^ 2 - (limSurvivalProb μ P hP) ^ 2| < ε / 3 := by
    simpa only [Real.dist_eq] using hR₂ R (le_trans (le_max_right R₁' R₂) hR)
  have hZ_prob : Tendsto (fun n ↦ (P_prob n).real {ω | ε / 6 ≤
      |((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) - survivalProb μ P hP R|})
      atTop (nhds 0) :=
    (hmlwc_conv.tendsto_measure_real_of_null_frontier (hmlwc_cont R).1 (hmlwc_cont R).2
      (by positivity : (0 : ℝ) < ε / 6)).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        congr 1; ext ω
        have hemp := empiricalMarkedMeasure_real_survivalEvent (G n ω) (m n ω) P hP R
        rw [hcard n hn] at hemp
        change (ε / 6 ≤ |(empiricalMarkedMeasure (G n ω) (m n ω) :
          Measure (MarkedRootedGraphClass M)).real (survivalEvent P hP R) -
          (μ : Measure (MarkedRootedGraphClass M)).real (survivalEvent P hP R)|) ↔ _
        rw [hemp, survivalProb_def]; rfl⟩)
  have hev_sub : ∀ᶠ n in atTop,
      (P_prob n).real {ω | ε <
        |(blockSqSum (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ^ 2 -
          (limSurvivalProb μ P hP) ^ 2|} ≤
      (P_prob n).real {ω | ε / 3 < |M_norm R n ω|} +
      (P_prob n).real {ω | ε / 6 ≤
        |((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) - survivalProb μ P hP R|} := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦
      (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hboth
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_r : (((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ)) ^ 2 =
        (blockSqSum (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ^ 2 +
          M_norm R n ω := by
      dsimp only [M_norm]; rw [hcard n hn, div_pow, ← add_div]; congr 1
      exact_mod_cast sq_card_eq_sum_sq_blocks_add_crossBlockPairs (B n ω)
        (Finset.Subset.trans (hB_core n ω) (survivingCoreFinset_subset_cascadeFinset _ _ _ R))
    have hZ_bnd : 0 ≤ ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) ∧
        ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) ≤ 1 := by
      have hc : (Fintype.card (V n) : ℝ) = (n : ℝ) := by exact_mod_cast hcard n hn
      exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_le_one hn_pos).mpr (by rw [← hc]; exact Nat.cast_le.mpr (Finset.card_le_univ _))⟩
    have hZ2_diff : |(((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ)) ^ 2 -
        (survivalProb μ P hP R) ^ 2| < ε / 3 := by
      have hfac : (((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ)) ^ 2 -
          (survivalProb μ P hP R) ^ 2 =
          (((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) + survivalProb μ P hP R) *
          (((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) -
            survivalProb μ P hP R) := by ring
      rw [hfac, abs_mul]
      have hsum_le : |((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) +
          survivalProb μ P hP R| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg hZ_bnd.1 (survivalProb_nonneg μ P hP R))]
        linarith [hZ_bnd.2, survivalProb_le_one μ P hP R]
      calc |((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) +
            survivalProb μ P hP R| *
          |((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) - survivalProb μ P hP R|
        _ ≤ 2 * |((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) -
            survivalProb μ P hP R| :=
          mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
        _ < ε / 3 := by linarith [hboth.2]
    have hid : (blockSqSum (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ^ 2 -
        (limSurvivalProb μ P hP) ^ 2 =
        ((((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ)) ^ 2 -
          (survivalProb μ P hP R) ^ 2) +
        ((survivalProb μ P hP R) ^ 2 - (limSurvivalProb μ P hP) ^ 2) + (-M_norm R n ω) := by
      linarith [hsq_r]
    have htri : |(blockSqSum (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ^ 2 -
        (limSurvivalProb μ P hP) ^ 2| ≤
        |(((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ)) ^ 2 -
          (survivalProb μ P hP R) ^ 2| +
        |(survivalProb μ P hP R) ^ 2 - (limSurvivalProb μ P hP) ^ 2| + |M_norm R n ω| := by
      rw [hid]
      calc _ ≤ |((((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ)) ^ 2 -
            (survivalProb μ P hP R) ^ 2) +
            ((survivalProb μ P hP R) ^ 2 - (limSurvivalProb μ P hP) ^ 2)| + |-M_norm R n ω| :=
          abs_add_le _ _
        _ ≤ _ := by rw [abs_neg]; gcongr; exact abs_add_le _ _
    linarith [hboth.1]
  have hsup_sum : Filter.limsup (fun n ↦ (P_prob n).real {ω | ε / 3 < |M_norm R n ω|} +
      (P_prob n).real {ω | ε / 6 ≤
        |((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) - survivalProb μ P hP R|}) atTop =
      Filter.limsup (fun n ↦ (P_prob n).real {ω | ε / 3 < |M_norm R n ω|}) atTop :=
    limsup_add_tendsto_zero
      (fun _ ↦ measureReal_nonneg) ⟨1, fun n ↦ prob_le_one (P_prob n) _⟩
      (fun _ ↦ measureReal_nonneg) ⟨1, fun n ↦ prob_le_one (P_prob n) _⟩ hZ_prob
  have hlimsup_le : Filter.limsup (fun n ↦ (P_prob n).real
      {ω | ε < |(blockSqSum (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ^ 2 -
        (limSurvivalProb μ P hP) ^ 2|}) atTop ≤
      Filter.limsup (fun n ↦ (P_prob n).real {ω | ε / 3 < |M_norm R n ω|}) atTop := by
    rw [← hsup_sum]
    refine limsup_le_limsup_of_bounds hev_sub (fun _ ↦ measureReal_nonneg) ⟨2, fun n ↦ ?_⟩
    linarith [prob_le_one (P_prob n) {ω | ε / 3 < |M_norm R n ω|},
      prob_le_one (P_prob n) {ω | ε / 6 ≤
        |((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) - survivalProb μ P hP R|}]
  have hR1'_val := hR₁' R (le_trans (le_max_left R₁' R₂) hR)
  have hnonneg_lhs : 0 ≤ Filter.limsup (fun n ↦ (P_prob n).real
      {ω | ε < |(blockSqSum (B n ω) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ^ 2 -
        (limSurvivalProb μ P hP) ^ 2|}) atTop :=
    limsup_nonneg_of_nonneg (fun _ ↦ measureReal_nonneg) ⟨1, fun n ↦ prob_le_one (P_prob n) _⟩
  have hnonneg_rhs : 0 ≤ Filter.limsup
      (fun n ↦ (P_prob n).real {ω | ε / 3 < |M_norm R n ω|}) atTop :=
    limsup_nonneg_of_nonneg (fun _ ↦ measureReal_nonneg) ⟨1, fun n ↦ prob_le_one (P_prob n) _⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_rhs] at hR1'_val
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_lhs]
  exact hlimsup_le.trans_lt hR1'_val

/-- **Lemma 3.3 (`lem:sum-squares`, Core partition)**: When `\eta > 0` and Condition 2.3 holds,
`n^{-2} \sum_{i \ge 1} |B_i|^2 \mathbf{1}_{\{B_i \subseteq A_R\}} =`
`\eta^2 + o_{R, n, \mathbb{P}}(1)` for `\mathcal{B}_{\mathrm{core}}`. -/
theorem sum_squares_estimate_core
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (hη_pos : 0 < limSurvivalProb μ P hP)
    (hcore : ConditionCore P_prob G m P)
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (hmeas_core : ∀ n (v : V n), MeasurableSet {ω | v ∈ survivingCoreFinset P (G n ω) (m n ω)}) :
    IsSmallOProb P_prob (fun R n ω ↦
      (blockSqSum (corePartition P (G n ω) (m n ω)) (cascadeFinset P (G n ω) (m n ω) R) : ℝ) /
        (n : ℝ) ^ 2 - (limSurvivalProb μ P hP) ^ 2) :=
  sum_squares_estimate_of_partition hcard hmlwc
    (fun n ω ↦ corePartition P (G n ω) (m n ω)) (fun _ _ ↦ by simp)
    (fun R n ↦ measurable_corePartition_crossBlockPairs R (hmeas_cas n R) (hmeas_core n))
    ((equivalent_almost_locality_core hcard hmlwc hη_pos hmeas_cas hmeas_core).mpr hcore)

/-- **Lemma 3.3 (`lem:sum-squares`, Component partition)**: When `\eta > 0` and Condition 2.4
holds, `n^{-2} \sum_{i \ge 1} |B_i|^2 \mathbf{1}_{\{B_i \subseteq A_R\}} =`
`\eta^2 + o_{R, n, \mathbb{P}}(1)` for `\mathcal{B}_{\mathrm{comp}}`. -/
theorem sum_squares_estimate_giant
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (hη_pos : 0 < limSurvivalProb μ P hP)
    (hgiant : ConditionGiant P_prob G m P)
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (hmeas_core : ∀ n (v : V n), MeasurableSet {ω | v ∈ survivingCoreFinset P (G n ω) (m n ω)})
    (hmeas_comp : ∀ n i (v : V n),
      MeasurableSet {ω | v ∈ survivingComponent P (G n ω) (m n ω) i}) :
    IsSmallOProb P_prob (fun R n ω ↦
      (blockSqSum (componentPartition P (G n ω) (m n ω))
        (cascadeFinset P (G n ω) (m n ω) R) : ℝ) / (n : ℝ) ^ 2 -
        (limSurvivalProb μ P hP) ^ 2) :=
  sum_squares_estimate_of_partition hcard hmlwc
    (fun n ω ↦ componentPartition P (G n ω) (m n ω)) (fun _ _ ↦ by simp)
    (fun R n ↦ measurable_componentPartition_crossBlockPairs R (hmeas_cas n R) (hmeas_core n)
      (hmeas_comp n))
    ((equivalent_almost_locality_giant hcard hmlwc hη_pos hmeas_cas hmeas_core hmeas_comp).mpr
      hgiant)

end MainTheorems

end Papers.arxiv_2609_16242
