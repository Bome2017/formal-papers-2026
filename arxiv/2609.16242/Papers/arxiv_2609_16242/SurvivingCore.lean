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

public import Papers.arxiv_2609_16242.LocalLimits

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Almost-Locality of the Surviving Core and Local Statistics

Formalization of Theorem 2.5 (`thm:almost-local`) and Theorem 2.6 (`thm:surviving-types`) of
Souvik Dhara, Manish Pandey, and Leonard J. Schulman,
*Cascade Surviving Cores via Local Limits* (`arXiv:2609.16242`), together with joint
satisfiability witnesses on `3`-cycles, under standard Lean axioms.

## Main declarations

- `almost_local_surviving_core`: equivalence of almost-locality with convergence in probability of
  `|\mathcal{CS}_{P, n}| / n` and `|\mathcal{C}_{P, n, (1)}| / n` to `\eta`, and vanishing of
  subleading components `|\mathcal{C}_{P, n, (i)}| / n` for `i \ge 2` (Theorem 2.5).
- `surviving_local_statistics`: convergence in probability of local statistics
  `|\mathcal{N}_Q(\mathcal{CS}_{P, n})| / n` and `|\mathcal{N}_Q(\mathcal{C}_{P, n, (1)})| / n`
  to `\eta^Q` (Theorem 2.6).
- `exists_assumptionMLWC_and_almostLocal_nontrivial`,
  `exists_positive_survivalProb_and_almostLocal_cycle`: joint satisfiability witnesses on
  `3`-cycles.

## Source correspondence

- `cascades.tex` (lines 339–359, 592–636), Theorem
  `thm:almost-local`: `almost_local_surviving_core`.
- `cascades.tex` (lines 361–389, 639–665), Theorem
  `thm:surviving-types`: `surviving_local_statistics`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16242

open Filter MeasureTheory PaperLib.SimpleGraph SimpleGraph TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

/-! ### Private analytic and measurability helpers -/

section Helpers

private lemma prob_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma integrable_of_nonneg_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x)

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

private lemma prob_diff_ge_le_inv_mul_uniformRootProb
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [Nonempty V]
    (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card V = n)
    (A B : Ω → Finset V)
    (hA_meas : ∀ v : V, MeasurableSet {ω | v ∈ A ω})
    (hB_meas : ∀ v : V, MeasurableSet {ω | v ∈ B ω})
    (f g : Ω → ℝ)
    (hdiff_le : ∀ ω, |f ω - g ω| ≤ (((A ω).card - (B ω).card : ℕ) : ℝ) / (n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    P_prob.real {ω | ε ≤ |f ω - g ω|} ≤
      ε⁻¹ * uniformRootProb P_prob (fun ω ↦ (A ω : Set V) \ (B ω : Set V)) := by
  classical
  have hset : ∀ ω, ((A ω : Set V) \ (B ω : Set V)) = ((A ω \ B ω : Finset V) : Set V) :=
    fun ω ↦ by simp [Finset.coe_sdiff]
  simp_rw [hset]
  rw [uniformRootProb_eq_integral_card_div P_prob (fun ω ↦ A ω \ B ω) fun v ↦ by
    have hs : {ω | v ∈ A ω \ B ω} = {ω | v ∈ A ω} \ {ω | v ∈ B ω} := by ext ω; simp
    rw [hs]; exact (hA_meas v).diff (hB_meas v), hcard]
  have hnonneg : ∀ ω, 0 ≤ ((A ω \ B ω).card : ℝ) / (n : ℝ) :=
    fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hint : Integrable (fun ω ↦ ((A ω \ B ω).card : ℝ) / (n : ℝ)) P_prob :=
    integrable_of_nonneg_le_one
      ((measurable_card_finset _ fun v ↦ by
        have hs : {ω | v ∈ A ω \ B ω} = {ω | v ∈ A ω} \ {ω | v ∈ B ω} := by ext ω; simp
        rw [hs]; exact (hA_meas v).diff (hB_meas v)).div_const _)
      hnonneg fun ω ↦ by
        rw [div_le_one (Nat.cast_pos.mpr (by omega)), ← hcard]
        exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hnonneg) hint ε
  rw [← le_div_iff₀' hε, div_eq_inv_mul] at hm
  have hsub_set : {ω | ε ≤ |f ω - g ω|} ⊆ {ω | ε ≤ ((A ω \ B ω).card : ℝ) / (n : ℝ)} := by
    intro ω (hω : ε ≤ |f ω - g ω|)
    refine hω.trans ((hdiff_le ω).trans ?_)
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    have hsub := Finset.card_sdiff_add_card_inter (A ω) (B ω)
    have hinter : (A ω ∩ B ω).card ≤ (B ω).card := Finset.card_le_card Finset.inter_subset_right
    omega
  exact (measureReal_mono hsub_set).trans hm

end Helpers

/-! ### Theorem 2.5: Almost-locality and size of the surviving core -/

section MainTheorems

variable {M : Type u} [MetricSpace M]

private theorem llN_iff_condition_of_subset
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (B : ∀ n, Ω n → Finset (V n))
    (hB_sub : ∀ n ω R, B n ω ⊆ cascadeFinset P (G n ω) (m n ω) R)
    (hB_meas : ∀ n (v : V n), MeasurableSet {ω | v ∈ B n ω}) :
    Tendsto
      (fun R ↦ Filter.limsup (fun n ↦ uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \ (B n ω : Set (V n)))) atTop)
      atTop (nhds 0) ↔
    ∀ ε > 0, Tendsto
      (fun n ↦ (P_prob n).real {ω | ε ≤ |((B n ω).card : ℝ) / (n : ℝ) - limSurvivalProb μ P hP|})
      atTop (nhds 0) := by
  classical
  obtain ⟨hmlwc_conv, hmlwc_cont⟩ := assumptionMLWC_iff.mp hmlwc
  let X : ℕ → ∀ n, Ω n → ℝ := fun R n ω ↦
    ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ)
  let Y : ∀ n, Ω n → ℝ := fun n ω ↦ ((B n ω).card : ℝ) / (n : ℝ)
  have hX_meas : ∀ R n, Measurable (X R n) := fun R n ↦
    (measurable_card_finset _ (hmeas_cas n R)).div_const _
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦
    (measurable_card_finset _ (hB_meas n)).div_const _
  have hX_prob : ∀ R, ∀ ε > 0, Tendsto
      (fun n ↦ (P_prob n).real {ω | ε ≤ |X R n ω - survivalProb μ P hP R|}) atTop (nhds 0) :=
    fun R ε hε ↦ (hmlwc_conv.tendsto_measure_real_of_null_frontier
      (hmlwc_cont R).1 (hmlwc_cont R).2 hε).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        congr 1; ext ω
        have hemp := empiricalMarkedMeasure_real_survivalEvent (G n ω) (m n ω) P hP R
        rw [hcard n hn] at hemp
        change (ε ≤ |(empiricalMarkedMeasure (G n ω) (m n ω) :
          Measure (MarkedRootedGraphClass M)).real (survivalEvent P hP R) -
          (μ : Measure (MarkedRootedGraphClass M)).real (survivalEvent P hP R)|) ↔ _
        rw [hemp, survivalProb_def]; rfl⟩)
  refine ⟨fun hcond ↦ ?_, fun hlln ↦ ?_⟩
  · refine tendsto_real_of_liminf_limsup_prob P_prob X Y (survivalProb μ P hP)
      (limSurvivalProb μ P hP) (fun ε hε ↦ ?_) hX_prob (tendsto_survivalProb μ P hP)
    have hsup_le : ∀ R,
        Filter.limsup (fun n ↦ (P_prob n).real {ω | ε ≤ |X R n ω - Y n ω|}) atTop ≤
          ε⁻¹ * Filter.limsup (fun n ↦ uniformRootProb (P_prob n)
            (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \ (B n ω : Set (V n))))
            atTop := by
      intro R
      rw [← limsup_const_mul_of_nonneg (inv_nonneg.mpr hε.le)
        (fun _ ↦ uniformRootProb_nonneg _ _) ⟨1, fun n ↦ uniformRootProb_le_one (P_prob n) _⟩]
      refine limsup_le_limsup_of_bounds
        (eventually_atTop.mpr ⟨1, fun n hn ↦ prob_diff_ge_le_inv_mul_uniformRootProb (P_prob n) hn
          (hcard n hn) _ _ (hmeas_cas n R) (hB_meas n) (X R n) (Y n) (fun ω ↦ ?_) hε⟩)
        (fun _ ↦ measureReal_nonneg)
        ⟨ε⁻¹ * 1, fun n ↦
          mul_le_mul_of_nonneg_left (uniformRootProb_le_one (P_prob n) _) (inv_nonneg.mpr hε.le)⟩
      have hle : ((B n ω).card : ℝ) / (n : ℝ) ≤
          ((cascadeFinset P (G n ω) (m n ω) R).card : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hB_sub n ω R)))
          (Nat.cast_nonneg _)
      dsimp only [X, Y]
      rw [abs_of_nonneg (sub_nonneg.mpr hle),
        Nat.cast_sub (Finset.card_le_card (hB_sub n ω R)), sub_div]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hcond.const_mul ε⁻¹)
      (fun _ ↦ limsup_nonneg_of_nonneg (fun _ ↦ measureReal_nonneg)
        ⟨1, fun n ↦ prob_le_one (P_prob n) _⟩) hsup_le
  · have hint_eq : ∀ R,
        Filter.limsup (fun n ↦ uniformRootProb (P_prob n)
          (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \ (B n ω : Set (V n))))
          atTop =
        Filter.limsup (fun n ↦ ∫ ω, (X R n ω - Y n ω) ∂(P_prob n)) atTop := fun R ↦
      Filter.limsup_congr (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hset : ∀ ω, ((cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \ (B n ω : Set (V n))) =
            ((cascadeFinset P (G n ω) (m n ω) R \ B n ω : Finset (V n)) : Set (V n)) :=
          fun ω ↦ by simp [Finset.coe_sdiff]
        simp_rw [hset]
        rw [uniformRootProb_eq_integral_card_div (P_prob n)
          (fun ω ↦ cascadeFinset P (G n ω) (m n ω) R \ B n ω) fun v ↦ ?_, hcard n hn]
        · exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only
            rw [Finset.card_sdiff_of_subset (hB_sub n ω R),
              Nat.cast_sub (Finset.card_le_card (hB_sub n ω R)), sub_div])
        · have hs : {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R \ B n ω} =
              {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R} \ {ω | v ∈ B n ω} := by ext ω; simp
          rw [hs]; exact (hmeas_cas n R v).diff (hB_meas n v)⟩)
    simp_rw [hint_eq]
    have hX_bnd : ∀ R n ω, 0 ≤ X R n ω ∧ X R n ω ≤ 1 := by
      intro R n ω
      by_cases hn0 : n = 0
      · subst hn0; simp [X]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hcard_n : (Fintype.card (V n) : ℝ) = (n : ℝ) := by
          exact_mod_cast hcard n (Nat.pos_of_ne_zero hn0)
        exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
          (div_le_one hn_pos).mpr
            (by rw [← hcard_n]; exact Nat.cast_le.mpr (Finset.card_le_univ _))⟩
    have hY_bnd : ∀ n ω, 0 ≤ Y n ω ∧ Y n ω ≤ 1 := by
      intro n ω
      by_cases hn0 : n = 0
      · subst hn0; simp [Y]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hcard_n : (Fintype.card (V n) : ℝ) = (n : ℝ) := by
          exact_mod_cast hcard n (Nat.pos_of_ne_zero hn0)
        exact ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
          (div_le_one hn_pos).mpr
            (by rw [← hcard_n]; exact Nat.cast_le.mpr (Finset.card_le_univ _))⟩
    have hY_exp := tendsto_real_integral_of_tendsto_in_prob_bounded P_prob Y hY_meas
      zero_le_one hY_bnd (limSurvivalProb μ P hP) hlln
    have hR_lim : ∀ R, Filter.limsup (fun n ↦ ∫ ω, (X R n ω - Y n ω) ∂(P_prob n)) atTop =
        survivalProb μ P hP R - limSurvivalProb μ P hP := fun R ↦
      ((tendsto_real_integral_of_tendsto_in_prob_bounded P_prob (X R) (hX_meas R) zero_le_one
        (hX_bnd R) (survivalProb μ P hP R) (hX_prob R)).sub hY_exp).congr (fun n ↦
          (integral_sub
            (integrable_of_nonneg_le_one (hX_meas R n)
              (fun ω ↦ (hX_bnd R n ω).1) (fun ω ↦ (hX_bnd R n ω).2))
            (integrable_of_nonneg_le_one (hY_meas n)
              (fun ω ↦ (hY_bnd n ω).1) (fun ω ↦ (hY_bnd n ω).2))).symm)
        |>.limsup_eq
    simp_rw [hR_lim]
    simpa only [sub_self] using (tendsto_survivalProb μ P hP).sub_const (limSurvivalProb μ P hP)

/-- **Theorem 2.5 (`thm:almost-local`, Almost-locality and size of the surviving core)**:
Under Assumption 2.1:
1. Condition 2.3 holds if and only if `|\mathcal{CS}_{P, n}| / n \xrightarrow{\mathbb{P}} \eta`.
2. Condition 2.4 holds if and only if `|\mathcal{C}_{P, n, (1)}| / n \xrightarrow{\mathbb{P}} \eta`.
3. Under Condition 2.4,
   `|\mathcal{C}_{P, n, (i)}| / n \xrightarrow{\mathbb{P}} 0` for every `i \ge 2`. -/
theorem almost_local_surviving_core
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P : VertexProperty.{u, 0} M} {r : ℕ} {hP : IsRLocal P r}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (hmeas_core : ∀ n (v : V n), MeasurableSet {ω | v ∈ survivingCoreFinset P (G n ω) (m n ω)})
    (hmeas_comp : ∀ n i (v : V n),
      MeasurableSet {ω | v ∈ survivingComponent P (G n ω) (m n ω) i}) :
    (ConditionCore P_prob G m P ↔
      ∀ ε > 0, Tendsto
        (fun n ↦ (P_prob n).real
          {ω | ε ≤ |((survivingCoreFinset P (G n ω) (m n ω)).card : ℝ) / (n : ℝ) -
            limSurvivalProb μ P hP|})
        atTop (nhds 0)) ∧
    (ConditionGiant P_prob G m P ↔
      ∀ ε > 0, Tendsto
        (fun n ↦ (P_prob n).real
          {ω | ε ≤ |((survivingComponent P (G n ω) (m n ω) 1).card : ℝ) / (n : ℝ) -
            limSurvivalProb μ P hP|})
        atTop (nhds 0)) ∧
    (ConditionGiant P_prob G m P →
      ∀ i ≥ 2, ∀ ε > 0, Tendsto
        (fun n ↦ (P_prob n).real
          {ω | ε ≤ |((survivingComponent P (G n ω) (m n ω) i).card : ℝ) / (n : ℝ)|})
        atTop (nhds 0)) := by
  have h1 : ConditionCore P_prob G m P ↔ _ :=
    (conditionCore_def P_prob G m P).trans (llN_iff_condition_of_subset hcard hmlwc hmeas_cas
      (fun n ω ↦ survivingCoreFinset P (G n ω) (m n ω))
      (fun n ω R ↦ survivingCoreFinset_subset_cascadeFinset P (G n ω) (m n ω) R) hmeas_core)
  have h2 : ConditionGiant P_prob G m P ↔ _ :=
    (conditionGiant_def P_prob G m P).trans (llN_iff_condition_of_subset hcard hmlwc hmeas_cas
      (fun n ω ↦ survivingComponent P (G n ω) (m n ω) 1)
      (fun n ω R ↦ survivingComponent_subset_cascadeFinset P (G n ω) (m n ω) 1 R)
      fun n ↦ hmeas_comp n 1)
  refine ⟨h1, h2, fun hgiant i hi ε hε ↦ ?_⟩
  have hsub : ∀ᶠ n in atTop,
      (P_prob n).real
        {ω | ε ≤ |((survivingComponent P (G n ω) (m n ω) i).card : ℝ) / (n : ℝ)|} ≤
      (P_prob n).real
        {ω | ε / 2 ≤ |((survivingCoreFinset P (G n ω) (m n ω)).card : ℝ) / (n : ℝ) -
          limSurvivalProb μ P hP|} +
      (P_prob n).real
        {ω | ε / 2 ≤ |((survivingComponent P (G n ω) (m n ω) 1).card : ℝ) / (n : ℝ) -
          limSurvivalProb μ P hP|} := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦
      (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hboth
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1_le : (survivingComponent P (G n ω) (m n ω) 1).card ≤
        (survivingCoreFinset P (G n ω) (m n ω)).card :=
      Finset.card_le_card (survivingComponent_subset_survivingCoreFinset P (G n ω) (m n ω) 1)
    have hsub_r : ((survivingComponent P (G n ω) (m n ω) i).card : ℝ) ≤
        ((survivingCoreFinset P (G n ω) (m n ω)).card : ℝ) -
          ((survivingComponent P (G n ω) (m n ω) 1).card : ℝ) := by
      have hnat : ((survivingComponent P (G n ω) (m n ω) i).card : ℝ) ≤
          (((survivingCoreFinset P (G n ω) (m n ω)).card -
            (survivingComponent P (G n ω) (m n ω) 1).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr (card_survivingComponent_le_sub P (G n ω) (m n ω) hi)
      rwa [Nat.cast_sub h1_le] at hnat
    have hdiv : ((survivingComponent P (G n ω) (m n ω) i).card : ℝ) / (n : ℝ) ≤
        ((survivingCoreFinset P (G n ω) (m n ω)).card : ℝ) / (n : ℝ) -
          ((survivingComponent P (G n ω) (m n ω) 1).card : ℝ) / (n : ℝ) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hsub_r hn_pos.le
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)] at hω
    linarith [(abs_sub_lt_iff.mp hboth.1).1, (abs_sub_lt_iff.mp hboth.2).2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using
      (h1.mp hgiant.conditionCore (ε / 2) (half_pos hε)).add (h2.mp hgiant (ε / 2) (half_pos hε)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hsub

/-! ### Theorem 2.6: Local statistics on the surviving core -/

private theorem surviving_local_statistics_of_subset
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P Q : VertexProperty.{u, 0} M} {r s : ℕ} {hP : IsRLocal P r} {hQ : IsRLocal Q s}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (hcontQ : ∀ R : ℕ, MeasurableSet (jointSurvivalEvent P Q hP hQ R) ∧
      (μ : Measure (MarkedRootedGraphClass M)) (frontier (jointSurvivalEvent P Q hP hQ R)) = 0)
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (B : ∀ n, Ω n → Finset (V n))
    (hB_sub : ∀ n ω R, B n ω ⊆ cascadeFinset P (G n ω) (m n ω) R)
    (hB_meas : ∀ n (v : V n), MeasurableSet {ω | v ∈ B n ω})
    (hB_lln : ∀ ε > 0, Tendsto
      (fun n ↦ (P_prob n).real {ω | ε ≤ |((B n ω).card : ℝ) / (n : ℝ) - limSurvivalProb μ P hP|})
      atTop (nhds 0)) :
    ∀ ε > 0, Tendsto
      (fun n ↦ (P_prob n).real
        {ω | ε ≤ |((localCountFinset Q (G n ω) (m n ω) (B n ω)).card : ℝ) / (n : ℝ) -
          limJointSurvivalProb μ P Q hP hQ|})
      atTop (nhds 0) := by
  obtain ⟨hmlwc_conv, _⟩ := assumptionMLWC_iff.mp hmlwc
  have hcondB := (llN_iff_condition_of_subset hcard hmlwc hmeas_cas B hB_sub hB_meas).mpr hB_lln
  let ZQ : ℕ → ∀ n, Ω n → ℝ := fun R n ω ↦
    ((localCountFinset Q (G n ω) (m n ω) (cascadeFinset P (G n ω) (m n ω) R)).card : ℝ) / (n : ℝ)
  let YQ : ∀ n, Ω n → ℝ := fun n ω ↦
    ((localCountFinset Q (G n ω) (m n ω) (B n ω)).card : ℝ) / (n : ℝ)
  have hZQ_prob : ∀ R, ∀ ε > 0, Tendsto
      (fun n ↦ (P_prob n).real {ω | ε ≤ |ZQ R n ω - jointSurvivalProb μ P Q hP hQ R|})
      atTop (nhds 0) := fun R ε hε ↦
    (hmlwc_conv.tendsto_measure_real_of_null_frontier (hcontQ R).1 (hcontQ R).2 hε).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        congr 1; ext ω
        have hemp := empiricalMarkedMeasure_real_jointSurvivalEvent (G n ω) (m n ω) P Q hP hQ R
        rw [hcard n hn] at hemp
        change (ε ≤ |(empiricalMarkedMeasure (G n ω) (m n ω) :
          Measure (MarkedRootedGraphClass M)).real (jointSurvivalEvent P Q hP hQ R) -
          (μ : Measure (MarkedRootedGraphClass M)).real (jointSurvivalEvent P Q hP hQ R)|) ↔ _
        rw [hemp, jointSurvivalProb_def]; rfl⟩)
  refine tendsto_real_of_liminf_limsup_prob P_prob ZQ YQ (jointSurvivalProb μ P Q hP hQ)
    (limJointSurvivalProb μ P Q hP hQ) (fun ε hε ↦ ?_) hZQ_prob
    (tendsto_jointSurvivalProb μ P Q hP hQ)
  have hsup_le : ∀ R,
      Filter.limsup (fun n ↦ (P_prob n).real {ω | ε ≤ |ZQ R n ω - YQ n ω|}) atTop ≤
        ε⁻¹ * Filter.limsup (fun n ↦ uniformRootProb (P_prob n)
          (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \ (B n ω : Set (V n))))
          atTop := by
    intro R
    rw [← limsup_const_mul_of_nonneg (inv_nonneg.mpr hε.le)
      (fun _ ↦ uniformRootProb_nonneg _ _) ⟨1, fun n ↦ uniformRootProb_le_one (P_prob n) _⟩]
    refine limsup_le_limsup_of_bounds
      (eventually_atTop.mpr ⟨1, fun n hn ↦ prob_diff_ge_le_inv_mul_uniformRootProb (P_prob n) hn
        (hcard n hn) _ _ (hmeas_cas n R) (hB_meas n) (ZQ R n) (YQ n) (fun ω ↦ ?_) hε⟩)
      (fun _ ↦ measureReal_nonneg)
      ⟨ε⁻¹ * 1, fun n ↦
        mul_le_mul_of_nonneg_left (uniformRootProb_le_one (P_prob n) _) (inv_nonneg.mpr hε.le)⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_le : (localCountFinset Q (G n ω) (m n ω) (B n ω)).card ≤
        (localCountFinset Q (G n ω) (m n ω) (cascadeFinset P (G n ω) (m n ω) R)).card :=
      Finset.card_le_card fun v hv ↦ by
        obtain ⟨hvB, hvQ⟩ := (mem_localCountFinset Q (G n ω) (m n ω) (B n ω) v).mp hv
        exact (mem_localCountFinset Q (G n ω) (m n ω) _ v).mpr ⟨hB_sub n ω R hvB, hvQ⟩
    dsimp only [ZQ, YQ]
    rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hcard_le)) hn_pos.le)]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hs_r : ((localCountFinset Q (G n ω) (m n ω)
        (cascadeFinset P (G n ω) (m n ω) R)).card -
        (localCountFinset Q (G n ω) (m n ω) (B n ω)).card : ℕ) ≤
        (((cascadeFinset P (G n ω) (m n ω) R).card - (B n ω).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_localCountFinset_sdiff_le Q (G n ω) (m n ω) (hB_sub n ω R))
    rwa [Nat.cast_sub hcard_le] at hs_r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hcondB.const_mul ε⁻¹)
    (fun _ ↦ limsup_nonneg_of_nonneg (fun _ ↦ measureReal_nonneg)
      ⟨1, fun n ↦ prob_le_one (P_prob n) _⟩) hsup_le

/-- **Theorem 2.6 (`thm:surviving-types`, Local statistics on the surviving core)**:
Under Assumption 2.1 and the `\mu`-continuity condition `\mu(\partial E_R^{P, Q}) = 0` for all
`R \ge 0`:
1. If `|\mathcal{CS}_{P, n}| / n \xrightarrow{\mathbb{P}} \eta`, then
   `|\mathcal{N}_Q(\mathcal{CS}_{P, n})| / n \xrightarrow{\mathbb{P}} \eta^Q`.
2. If `|\mathcal{C}_{P, n, (1)}| / n \xrightarrow{\mathbb{P}} \eta`, then
   `|\mathcal{N}_Q(\mathcal{C}_{P, n, (1)})| / n \xrightarrow{\mathbb{P}} \eta^Q`. -/
theorem surviving_local_statistics
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P_prob : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P_prob n)]
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (hcard : ∀ n, 1 ≤ n → Fintype.card (V n) = n)
    {G : ∀ n, Ω n → SimpleGraph (V n)} {m : ∀ n, Ω n → V n → M}
    {μ : ProbabilityMeasure (MarkedRootedGraphClass M)}
    {P Q : VertexProperty.{u, 0} M} {r s : ℕ} {hP : IsRLocal P r} {hQ : IsRLocal Q s}
    (hmlwc : AssumptionMLWC P_prob G m μ P hP)
    (hcontQ : ∀ R : ℕ, MeasurableSet (jointSurvivalEvent P Q hP hQ R) ∧
      (μ : Measure (MarkedRootedGraphClass M)) (frontier (jointSurvivalEvent P Q hP hQ R)) = 0)
    (hmeas_cas : ∀ n R (v : V n), MeasurableSet {ω | v ∈ cascadeFinset P (G n ω) (m n ω) R})
    (hmeas_core : ∀ n (v : V n), MeasurableSet {ω | v ∈ survivingCoreFinset P (G n ω) (m n ω)})
    (hmeas_comp : ∀ n i (v : V n),
      MeasurableSet {ω | v ∈ survivingComponent P (G n ω) (m n ω) i}) :
    ((∀ ε > 0, Tendsto
        (fun n ↦ (P_prob n).real
          {ω | ε ≤ |((survivingCoreFinset P (G n ω) (m n ω)).card : ℝ) / (n : ℝ) -
            limSurvivalProb μ P hP|})
        atTop (nhds 0)) →
      ∀ ε > 0, Tendsto
        (fun n ↦ (P_prob n).real
          {ω | ε ≤ |((localCountFinset Q (G n ω) (m n ω)
            (survivingCoreFinset P (G n ω) (m n ω))).card : ℝ) / (n : ℝ) -
            limJointSurvivalProb μ P Q hP hQ|})
        atTop (nhds 0)) ∧
    ((∀ ε > 0, Tendsto
        (fun n ↦ (P_prob n).real
          {ω | ε ≤ |((survivingComponent P (G n ω) (m n ω) 1).card : ℝ) / (n : ℝ) -
            limSurvivalProb μ P hP|})
        atTop (nhds 0)) →
      ∀ ε > 0, Tendsto
        (fun n ↦ (P_prob n).real
          {ω | ε ≤ |((localCountFinset Q (G n ω) (m n ω)
            (survivingComponent P (G n ω) (m n ω) 1)).card : ℝ) / (n : ℝ) -
            limJointSurvivalProb μ P Q hP hQ|})
        atTop (nhds 0)) :=
  ⟨surviving_local_statistics_of_subset hcard hmlwc hcontQ hmeas_cas
      (fun n ω ↦ survivingCoreFinset P (G n ω) (m n ω))
      (fun n ω R ↦ survivingCoreFinset_subset_cascadeFinset P (G n ω) (m n ω) R) hmeas_core,
    surviving_local_statistics_of_subset hcard hmlwc hcontQ hmeas_cas
      (fun n ω ↦ survivingComponent P (G n ω) (m n ω) 1)
      (fun n ω R ↦ survivingComponent_subset_cascadeFinset P (G n ω) (m n ω) 1 R)
      fun n ↦ hmeas_comp n 1⟩

end MainTheorems

/-! ### Intended-domain non-vacuity witnesses on `cycleGraph 3` -/

section SanityWitness

private noncomputable def cycleThreeRootedClass : MarkedRootedGraphClass ℝ :=
  MarkedRootedGraphClass.ofComponent (cycleGraph 3) 0 (fun _ ↦ (0 : ℝ))
    (fun _ ↦ Fintype.ofFinite _)

private lemma cycleThree_ofComponent_eq (v : Fin 3) :
    MarkedRootedGraphClass.ofComponent (cycleGraph 3) v (fun _ ↦ (0 : ℝ))
      (fun _ ↦ Fintype.ofFinite _) = cycleThreeRootedClass := by
  let e : cycleGraph 3 ≃g cycleGraph 3 :=
    { toEquiv := Equiv.subLeft v
      map_rel_iff' := by
        intro a b
        fin_cases v <;> fin_cases a <;> fin_cases b <;> decide }
  have hv : e v = 0 := by dsimp only [e]; fin_cases v <;> decide
  exact MarkedRootedGraphClass.ofComponent_eq_of_iso (m₂ := fun _ : Fin 3 ↦ (0 : ℝ))
    e hv (fun _ ↦ rfl) _ _

private lemma minDegreeProp_isRLocal {M : Type u} (d : ℕ) :
    IsRLocal (minDegreeProp (M := M) d) 1 := by
  intro V₁ V₂ G₁ m₁ v₁ G₂ m₂ v₂ ⟨φ, hroot, _⟩
  simp only [minDegreeProp_apply]
  suffices h : (G₁.neighborSet v₁).encard = (G₂.neighborSet v₂).encard by rw [h]
  have hle1 : ∀ {W : Type _} (H : SimpleGraph W) {a b : W}, H.Adj a b → H.edist a b ≤ (1 : ℕ) :=
    fun {_} H {a b} hadj ↦ le_trans (SimpleGraph.edist_le hadj.toWalk) (by simp)
  let f : G₁.neighborSet v₁ → G₂.neighborSet v₂ := fun u ↦
    ⟨(φ ⟨u.1, hle1 G₁ u.2⟩).1, by
      have hadj : (G₁.induce {w | G₁.edist v₁ w ≤ (1 : ℕ)}).Adj
          ⟨v₁, by simp⟩ ⟨u.1, hle1 G₁ u.2⟩ := u.2
      have hmap := φ.map_rel_iff.mpr hadj
      have hroot' : φ ⟨v₁, by simp⟩ = ⟨v₂, by simp⟩ := Subtype.ext hroot
      rw [hroot'] at hmap
      exact hmap⟩
  let g : G₂.neighborSet v₂ → G₁.neighborSet v₁ := fun w ↦
    ⟨(φ.symm ⟨w.1, hle1 G₂ w.2⟩).1, by
      have hadj : (G₂.induce {z | G₂.edist v₂ z ≤ (1 : ℕ)}).Adj
          ⟨v₂, by simp⟩ ⟨w.1, hle1 G₂ w.2⟩ := w.2
      have hmap := φ.symm.map_rel_iff.mpr hadj
      have hsymm : φ.symm ⟨v₂, by simp⟩ = ⟨v₁, by simp⟩ :=
        φ.symm_apply_eq.mpr (Subtype.ext hroot).symm
      rw [hsymm] at hmap
      exact hmap⟩
  refine Set.encard_congr ⟨f, g, fun u ↦ Subtype.ext ?_, fun w ↦ Subtype.ext ?_⟩
  · dsimp only [f, g]
    exact congrArg Subtype.val (φ.symm_apply_apply ⟨u.1, _⟩)
  · dsimp only [f, g]
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨w.1, _⟩)

private lemma cycleThree_cascadeSet_eq_univ (t : ℕ) :
    cascadeSet (minDegreeProp (M := ℝ) 2) (cycleGraph 3) (fun _ ↦ 0) t = Set.univ := by
  induction t with
  | zero => exact cascadeSet_zero _ _ _
  | succ t ih =>
      rw [cascadeSet_succ, ih]; ext v
      simp only [minDegreeProp_apply, Nat.cast_ofNat, Set.mem_ofPred_eq, Set.mem_univ,
        exists_true_left]
      have hpair : ∀ u : Fin 3,
          (((cycleGraph 3).induce (Set.univ : Set (Fin 3))).neighborSet ⟨u, trivial⟩).encard =
            2 := by
        intro u
        have hset : (((cycleGraph 3).induce (Set.univ : Set (Fin 3))).neighborSet ⟨u, trivial⟩) =
            {w : (Set.univ : Set (Fin 3)) | w ≠ ⟨u, trivial⟩} := by
          ext ⟨w, hw⟩; cases hw; fin_cases u <;> fin_cases w <;> decide
        rw [hset]
        fin_cases u
        · have h0 : {w : (Set.univ : Set (Fin 3)) | w ≠ ⟨(0 : Fin 3), trivial⟩} =
              {⟨1, trivial⟩, ⟨2, trivial⟩} := by
            ext ⟨w, hw⟩; cases hw; fin_cases w <;> decide
          change {w : (Set.univ : Set (Fin 3)) | w ≠ ⟨(0 : Fin 3), trivial⟩}.encard = 2
          rw [h0, Set.encard_pair (by decide)]
        · have h1 : {w : (Set.univ : Set (Fin 3)) | w ≠ ⟨(1 : Fin 3), trivial⟩} =
              {⟨0, trivial⟩, ⟨2, trivial⟩} := by
            ext ⟨w, hw⟩; cases hw; fin_cases w <;> decide
          change {w : (Set.univ : Set (Fin 3)) | w ≠ ⟨(1 : Fin 3), trivial⟩}.encard = 2
          rw [h1, Set.encard_pair (by decide)]
        · have h2 : {w : (Set.univ : Set (Fin 3)) | w ≠ ⟨(2 : Fin 3), trivial⟩} =
              {⟨0, trivial⟩, ⟨1, trivial⟩} := by
            ext ⟨w, hw⟩; cases hw; fin_cases w <;> decide
          change {w : (Set.univ : Set (Fin 3)) | w ≠ ⟨(2 : Fin 3), trivial⟩}.encard = 2
          rw [h2, Set.encard_pair (by decide)]
      rw [hpair v]; simp

/-- **Non-vacuity witness 1**: On a sequence of `3`-cycles (`Nontrivial (V n)`, `G n ω ≠ ⊥`)
with `M = \mathbb{R}`, Assumption 2.1, Condition 2.3, and Condition 2.4 hold jointly. -/
theorem exists_assumptionMLWC_and_almostLocal_nontrivial :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P_prob : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P_prob n))
      (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (_ : ∀ n, Nontrivial (V n))
      (G : ∀ n, Ω n → SimpleGraph (V n)) (m : ∀ n, Ω n → V n → ℝ)
      (μ : ProbabilityMeasure (MarkedRootedGraphClass ℝ))
      (P : VertexProperty.{0, 0} ℝ) (r : ℕ) (hP : IsRLocal P r),
      (∀ n ω, G n ω ≠ ⊥) ∧
      AssumptionMLWC P_prob G m μ P hP ∧
      ConditionCore P_prob G m P ∧
      ConditionGiant P_prob G m P := by
  let Ω : ℕ → Type := fun _ ↦ Unit
  let mΩ : ∀ n, MeasurableSpace (Ω n) := fun _ ↦ ⊤
  let P_prob : ∀ n, Measure (Ω n) := fun _ ↦ Measure.dirac ()
  let V : ℕ → Type := fun _ ↦ Fin 3
  let G : ∀ n, Ω n → SimpleGraph (V n) := fun _ _ ↦ cycleGraph 3
  let m : ∀ n, Ω n → V n → ℝ := fun _ _ _ ↦ 0
  let μ : ProbabilityMeasure (MarkedRootedGraphClass ℝ) :=
    ⟨Measure.dirac cycleThreeRootedClass, inferInstance⟩
  let P : VertexProperty.{0, 0} ℝ := ⟨fun {_} _ _ _ ↦ False⟩
  have hP : IsRLocal P 0 := fun {_ _} _ _ _ _ _ _ _ ↦ Iff.rfl
  have hG_ne_bot : ∀ n ω, G n ω ≠ ⊥ := fun _ _ h ↦ by
    have hadj : (cycleGraph 3).Adj 0 1 := by decide
    dsimp only [G] at h
    rw [h] at hadj; exact hadj
  have hemp_eq : ∀ n, empiricalMarkedMeasure (G n ()) (m n ()) = μ := fun n ↦ Subtype.ext <| by
    change (empiricalMarkedMeasure (cycleGraph 3) (fun _ ↦ (0 : ℝ)) :
      Measure (MarkedRootedGraphClass ℝ)) = (μ : Measure (MarkedRootedGraphClass ℝ))
    rw [coe_empiricalMarkedMeasure]
    simp only [cycleThree_ofComponent_eq, Finset.sum_const, Finset.card_univ]
    rw [Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, Nat.cast_ofNat, smul_smul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
    rfl
  have hcas_succ : ∀ {W : Type} (G' : SimpleGraph W) (m' : W → ℝ) (k : ℕ),
      cascadeSet P G' m' (k + 1) = ∅ := fun G' m' k ↦ by
    ext v; simp [mem_cascadeSet_succ, P]
  have hmlwc : AssumptionMLWC P_prob G m μ P hP := by
    rw [assumptionMLWC_iff]
    refine ⟨?_, fun R ↦ ?_⟩
    · rw [tendstoWeakInProb_iff]
      intro f ε hε
      refine ((tendstoWeakInProb_iff.mp (tendstoWeakInProb_const P_prob μ)) f ε hε).congr fun n ↦ ?_
      congr 1; ext ω; cases ω
      simp only [Set.mem_ofPred_eq, hemp_eq n]
    · cases R with
      | zero =>
          have huniv : survivalEvent P hP 0 = Set.univ := by
            ext q
            refine MarkedRootedGraphClass.ind (p := fun x ↦ x ∈ survivalEvent P hP 0 ↔ x ∈ Set.univ)
              (fun H ↦ by simp [cascadeSet_zero]) q
          rw [huniv, frontier_univ]; exact ⟨MeasurableSet.univ, measure_empty⟩
      | succ k =>
          have hemp : survivalEvent P hP (k + 1) = ∅ := by
            ext q
            refine MarkedRootedGraphClass.ind
              (p := fun x ↦ x ∈ survivalEvent P hP (k + 1) ↔ x ∈ (∅ : Set _))
              (fun H ↦ by simp [hcas_succ]) q
          rw [hemp, frontier_empty]; exact ⟨MeasurableSet.empty, measure_empty⟩
  have hgiant : ConditionGiant P_prob G m P := by
    rw [conditionGiant_def]
    have hev : ∀ᶠ R in atTop, Filter.limsup
        (fun n ↦ uniformRootProb (P_prob n)
          (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
            (survivingComponent P (G n ω) (m n ω) 1 : Set (V n)))) atTop = 0 := by
      refine eventually_atTop.mpr ⟨1, fun R hR ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hR)
      have h0 : ∀ n, uniformRootProb (P_prob n)
          (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) (k + 1) : Set (V n)) \
            (survivingComponent P (G n ω) (m n ω) 1 : Set (V n))) = 0 := by
        intro n
        have hemp_set : {p : Ω n × V n | p.2 ∈ (cascadeFinset P (G n p.1) (m n p.1) (k + 1) :
            Set (V n)) \ (survivingComponent P (G n p.1) (m n p.1) 1 : Set (V n))} = ∅ := by
          ext ⟨ω, v⟩
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Finset.mem_coe,
            mem_cascadeFinset, Set.mem_empty_iff_false, iff_false, not_and]
          intro hv; rw [hcas_succ] at hv; exact hv.elim
        simp only [uniformRootProb_def, hemp_set, measureReal_empty]
      simp_rw [h0]; exact tendsto_const_nhds.limsup_eq
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact ⟨Ω, mΩ, P_prob, fun _ ↦ inferInstance, V, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, G, m, μ, P, 0, hP,
    hG_ne_bot, hmlwc, hgiant.conditionCore, hgiant⟩

/-- **Non-vacuity witness 2 (`2`-core on `cycleGraph 3`, `\eta = 1 > 0`)**: On `3`-cycles with the
`1`-local `2`-core property `minDegreeProp 2`, the limiting survival probability is `\eta = 1 > 0`,
the empirical neighborhood measure converges in probability to `\mu`, and both Condition 2.3 and
Condition 2.4 hold jointly. -/
theorem exists_positive_survivalProb_and_almostLocal_cycle :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P_prob : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P_prob n))
      (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (_ : ∀ n, Nontrivial (V n))
      (G : ∀ n, Ω n → SimpleGraph (V n)) (m : ∀ n, Ω n → V n → ℝ)
      (μ : ProbabilityMeasure (MarkedRootedGraphClass ℝ))
      (P : VertexProperty.{0, 0} ℝ) (r : ℕ) (hP : IsRLocal P r),
      limSurvivalProb μ P hP = 1 ∧
      TendstoWeakInProb P_prob (fun n ω ↦ empiricalMarkedMeasure (G n ω) (m n ω)) μ ∧
      ConditionCore P_prob G m P ∧
      ConditionGiant P_prob G m P := by
  let Ω : ℕ → Type := fun _ ↦ Unit
  let mΩ : ∀ n, MeasurableSpace (Ω n) := fun _ ↦ ⊤
  let P_prob : ∀ n, Measure (Ω n) := fun _ ↦ Measure.dirac ()
  let V : ℕ → Type := fun _ ↦ Fin 3
  let G : ∀ n, Ω n → SimpleGraph (V n) := fun _ _ ↦ cycleGraph 3
  let m : ∀ n, Ω n → V n → ℝ := fun _ _ _ ↦ 0
  let μ : ProbabilityMeasure (MarkedRootedGraphClass ℝ) :=
    ⟨Measure.dirac cycleThreeRootedClass, inferInstance⟩
  let P : VertexProperty.{0, 0} ℝ := minDegreeProp 2
  have hP : IsRLocal P 1 := minDegreeProp_isRLocal 2
  have hcore_univ : survivingCoreFinset P (cycleGraph 3) (fun _ ↦ 0) = Finset.univ := by
    ext v
    simp [P, mem_survivingCoreFinset, mem_survivingCoreSet, cycleThree_cascadeSet_eq_univ]
  have hcomp1_univ : survivingComponent P (cycleGraph 3) (fun _ ↦ 0) 1 = Finset.univ := by
    have : Nonempty (survivingCoreSet P (cycleGraph 3) (fun _ ↦ 0)) :=
      ⟨⟨0, by simp [P, mem_survivingCoreSet, cycleThree_cascadeSet_eq_univ]⟩⟩
    have hconn : (survivingCoreGraph P (cycleGraph 3) (fun _ ↦ 0)).Connected := by
      refine Connected.mk fun a b ↦ ?_
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      fin_cases a <;> fin_cases b
      · exact Reachable.refl _
      · exact Adj.reachable (show (cycleGraph 3).Adj (0 : Fin 3) 1 by decide)
      · exact Adj.reachable (show (cycleGraph 3).Adj (0 : Fin 3) 2 by decide)
      · exact Adj.reachable (show (cycleGraph 3).Adj (1 : Fin 3) 0 by decide)
      · exact Reachable.refl _
      · exact Adj.reachable (show (cycleGraph 3).Adj (1 : Fin 3) 2 by decide)
      · exact Adj.reachable (show (cycleGraph 3).Adj (2 : Fin 3) 0 by decide)
      · exact Adj.reachable (show (cycleGraph 3).Adj (2 : Fin 3) 1 by decide)
      · exact Reachable.refl _
    rw [survivingComponent_one_eq_survivingCoreFinset_of_connected P (cycleGraph 3) (fun _ ↦ 0)
      hconn, hcore_univ]
  have hη_eq : limSurvivalProb μ P hP = 1 := by
    have hR : ∀ R : ℕ, survivalProb μ P hP R = 1 := fun R ↦ by
      rw [survivalProb_def]
      have hmem : cycleThreeRootedClass ∈ survivalEvent P hP R := by
        rw [cycleThreeRootedClass, mem_survivalEvent_ofComponent]
        simp [P, cycleThree_cascadeSet_eq_univ]
      change ((Measure.dirac cycleThreeRootedClass) (survivalEvent P hP R)).toReal = 1
      rw [Measure.dirac_apply, Set.indicator_of_mem hmem]
      simp
    simp_rw [limSurvivalProb_def, hR]
    exact ciInf_const
  have hemp_eq : ∀ n, empiricalMarkedMeasure (G n ()) (m n ()) = μ := fun n ↦ Subtype.ext <| by
    change (empiricalMarkedMeasure (cycleGraph 3) (fun _ ↦ (0 : ℝ)) :
      Measure (MarkedRootedGraphClass ℝ)) = (μ : Measure (MarkedRootedGraphClass ℝ))
    rw [coe_empiricalMarkedMeasure]
    simp only [cycleThree_ofComponent_eq, Finset.sum_const, Finset.card_univ]
    rw [Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, Nat.cast_ofNat, smul_smul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
    rfl
  have htw : TendstoWeakInProb P_prob (fun n ω ↦ empiricalMarkedMeasure (G n ω) (m n ω)) μ := by
    rw [tendstoWeakInProb_iff]
    intro f ε hε
    refine ((tendstoWeakInProb_iff.mp (tendstoWeakInProb_const P_prob μ)) f ε hε).congr fun n ↦ ?_
    congr 1; ext ω; cases ω
    simp only [Set.mem_ofPred_eq, hemp_eq n]
  have hgiant : ConditionGiant P_prob G m P := by
    have h0 : ∀ R n, uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
          (survivingComponent P (G n ω) (m n ω) 1 : Set (V n))) = 0 := by
      intro R n
      have hemp_set : {p : Ω n × V n | p.2 ∈ (cascadeFinset P (G n p.1) (m n p.1) R :
          Set (V n)) \ (survivingComponent P (G n p.1) (m n p.1) 1 : Set (V n))} = ∅ := by
        ext ⟨ω, v⟩
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Finset.mem_coe,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hmem
        have hG0 : G n ω = cycleGraph 3 := rfl
        have hm0 : m n ω = fun _ ↦ 0 := rfl
        rw [hG0, hm0, hcomp1_univ] at hmem
        exact absurd (Finset.mem_univ v) hmem
      simp only [uniformRootProb_def, hemp_set, measureReal_empty]
    have hlim0 : ∀ R, Filter.limsup (fun n ↦ uniformRootProb (P_prob n)
        (fun ω ↦ (cascadeFinset P (G n ω) (m n ω) R : Set (V n)) \
          (survivingComponent P (G n ω) (m n ω) 1 : Set (V n)))) atTop = 0 := fun R ↦ by
      simp_rw [h0 R]; exact tendsto_const_nhds.limsup_eq
    rw [conditionGiant_def]; simp_rw [hlim0]; exact tendsto_const_nhds
  exact ⟨Ω, mΩ, P_prob, fun _ ↦ inferInstance, V, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, G, m, μ, P, 1, hP,
    hη_eq, htw, hgiant.conditionCore, hgiant⟩

end SanityWitness

end Papers.arxiv_2609_16242
