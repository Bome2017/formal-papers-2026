module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.LaguerreTessellation.Basic
public import PaperLib.Probability.Ergodic.SpatialErgodic
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-! # Exclusion Regions, Support Operations, and Joint Laguerre Cell Measurability

Paper-specific measurability, counting-measure support identities, crystallization equivalence,
and spatial shift equivariance for `Metric.laguerreCell μ.support` in `arXiv:2606.02065v1`.

## Main declarations
- `setA`, `setA_vadd_eq`, `isOpen_setA`, `measurableSet_setA`
- `mem_laguerreCell_support_iff_measure_zero`, `measurableSet_mem_laguerreCell_support`,
  `mem_laguerreCell_support_add_iff_measure_setA_eq_zero`
- `support_add_dirac`, `support_map_homeomorph`, `support_markedShift`,
  `laguerreCell_support_markedShift`, `support_eq_atoms_of_isLocallyFinite_isIntegerValued`
- `ae_measure_upperHalf_compl_eq_zero`, `crystallization_iff_mem_laguerreCell`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`): Section 2
(`\label{reconstruction_preliminaries}`, `\label{prelim_laguerre}`, `\label{set_A_xhy}`). -/

public section
noncomputable section

open scoped Pointwise ENNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_02065

section ExclusionAndSupport

/-- Exclusion region `A_{x, h, y}` such that `y ∈ C((x, h), η) - x ↔ η(A_{x, h, y}) = 0`. -/
def setA {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | 0 < p.2 ∧ ‖x + y - p.1‖ ^ 2 < ‖y‖ ^ 2 + h - p.2}

/-- Definitional equality for `setA`. -/
lemma setA_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    setA x h y = {p | 0 < p.2 ∧ ‖x + y - p.1‖ ^ 2 < ‖y‖ ^ 2 + h - p.2} := by rfl

/-- Membership characterization for `setA`. -/
@[simp] lemma mem_setA_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {h : ℝ}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ setA x h y ↔ 0 < p.2 ∧ ‖x + y - p.1‖ ^ 2 < ‖y‖ ^ 2 + h - p.2 := by rfl

/-- `setA x h y` is open, hence Borel measurable. -/
lemma isOpen_setA {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    IsOpen (setA x h y) := by
  rw [setA_def, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (by fun_prop) (by fun_prop))

/-- Borel measurability of `setA x h y`. -/
lemma measurableSet_setA {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    MeasurableSet (setA x h y) := (isOpen_setA x y h).measurableSet

/-- Spatial translation of `setA 0 h y` by `x`. -/
lemma setA_vadd_eq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1 + x, p.2)) '' setA 0 h y = setA x h y := by
  ext ⟨q1, q2⟩
  rw [mem_image, mem_setA_iff]
  constructor
  · rintro ⟨⟨x', h'⟩, hmem, heq⟩
    rw [mem_setA_iff, zero_add] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨hmem.1, ?_⟩
    simpa [show x + y - (x' + x) = y - x' by abel] using hmem.2
  · rintro ⟨hq2, hlt⟩
    refine ⟨(q1 - x, q2), ?_, Prod.ext (sub_add_cancel q1 x) rfl⟩
    rw [mem_setA_iff, zero_add]
    exact ⟨hq2, by rwa [show y - (q1 - x) = x + y - q1 by abel]⟩

private lemma open_subset_closed_iff_dense {X : Type*} [TopologicalSpace X]
    {D : ℕ → X} (hD : DenseRange D) {o F : Set X} (ho : IsOpen o) (hF : IsClosed F) :
    (∀ z ∈ o, z ∈ F) ↔ ∀ m : ℕ, D m ∈ o → D m ∈ F := by
  refine ⟨fun h m hm ↦ h _ hm, fun h z hz ↦ ?_⟩
  by_contra hznF
  have hs : IsOpen (o ∩ Fᶜ) := ho.inter hF.isOpen_compl
  obtain ⟨m, hmo, hmnF⟩ := hD.exists_mem_open hs ⟨z, hz, hznF⟩
  exact hmnF (h m hmo)

private lemma measure_open_lt_eq_zero_iff_dense {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    μ {q | Metric.laguerreWeightPower y q < Metric.laguerreWeightPower y p} = 0 ↔
      ∀ (n : ℕ) (q : ℚ) (_ : 0 < q) (a b : ℚ) (_ : a < b) (k : ℕ),
        (∀ m : ℕ, TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d) × ℝ) m ∈
          Metric.ball (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) n) (q : ℝ) ×ˢ
            Set.Ioo (a : ℝ) (b : ℝ) →
          Metric.laguerreWeightPower y
            (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d) × ℝ) m) ≤
            Metric.laguerreWeightPower y p - 1 / ((k : ℝ) + 1)) →
        μ (Metric.ball (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) n) (q : ℝ) ×ˢ
          Set.Ioo (a : ℝ) (b : ℝ)) = 0 := by
  let ds := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d))
  let D := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d) × ℝ)
  have hds : DenseRange ds := TopologicalSpace.denseRange_denseSeq _
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {q | Metric.laguerreWeightPower y q < Metric.laguerreWeightPower y p}
  have hpow_cont : Continuous fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Metric.laguerreWeightPower y z := by
    change Continuous fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖y - z.1‖ ^ 2 + z.2
    fun_prop
  constructor
  · intro hU0 n q hq a b hab k hmk
    let box : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
      Metric.ball (ds n) (q : ℝ) ×ˢ Set.Ioo (a : ℝ) (b : ℝ)
    let Fk : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
      {z | Metric.laguerreWeightPower y z ≤
        Metric.laguerreWeightPower y p - 1 / ((k : ℝ) + 1)}
    have hbox_open : IsOpen box := Metric.isOpen_ball.prod isOpen_Ioo
    have hFk_closed : IsClosed Fk := isClosed_le hpow_cont continuous_const
    have hsub : box ⊆ U := by
      intro z hz
      have hzFk : z ∈ Fk := (open_subset_closed_iff_dense hD hbox_open hFk_closed).mpr hmk z hz
      change Metric.laguerreWeightPower y z ≤
        Metric.laguerreWeightPower y p - 1 / ((k : ℝ) + 1) at hzFk
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact lt_of_le_of_lt hzFk (sub_lt_self _ hpos)
    exact measure_mono_null hsub hU0
  · intro h
    let J : Set (ℕ × ℚ × ℚ × ℚ × ℕ) :=
      {t | 0 < t.2.1 ∧ t.2.2.1 < t.2.2.2.1 ∧
        ∀ m : ℕ, D m ∈ Metric.ball (ds t.1) (t.2.1 : ℝ) ×ˢ
          Set.Ioo (t.2.2.1 : ℝ) (t.2.2.2.1 : ℝ) →
          Metric.laguerreWeightPower y (D m) ≤
            Metric.laguerreWeightPower y p - 1 / ((t.2.2.2.2 : ℝ) + 1)}
    have hsub : U ⊆ ⋃ t : J,
        Metric.ball (ds t.1.1) (t.1.2.1 : ℝ) ×ˢ
          Set.Ioo (t.1.2.2.1 : ℝ) (t.1.2.2.2.1 : ℝ) := by
      rintro ⟨z₁, z₂⟩ hzU
      have hδ : 0 < Metric.laguerreWeightPower y p - Metric.laguerreWeightPower y (z₁, z₂) :=
        sub_pos.mpr hzU
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      let Vk : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
        {z | Metric.laguerreWeightPower y z <
          Metric.laguerreWeightPower y p - 1 / ((k : ℝ) + 1)}
      have hVk_open : IsOpen Vk := isOpen_lt hpow_cont continuous_const
      have hzVk : (z₁, z₂) ∈ Vk := by change _ < _; linarith
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVk_open (z₁, z₂) hzVk
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (half_pos hε)
      have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      obtain ⟨n, hnw⟩ := hds.exists_mem_open Metric.isOpen_ball
        ⟨z₁, Metric.mem_ball_self hq_real_pos⟩
      have hdn : dist z₁ (ds n) < (q : ℝ) := by simpa [dist_comm] using hnw
      obtain ⟨a, ha_lo, ha_hi⟩ := exists_rat_btwn (sub_lt_self z₂ hε)
      obtain ⟨b, hb_lo, hb_hi⟩ := exists_rat_btwn (lt_add_of_pos_right z₂ hε)
      have hab : a < b := by exact_mod_cast ha_hi.trans hb_lo
      have hq0 : (0 : ℚ) < q := by exact_mod_cast hq_pos
      have hmemJ : (n, q, a, b, k) ∈ J := by
        refine ⟨hq0, hab, fun m hm ↦ ?_⟩
        have hm1 : dist (D m).1 z₁ < ε := by
          have hd1 : dist (D m).1 (ds n) < (q : ℝ) := Metric.mem_ball.mp hm.1
          have hd2 : dist (ds n) z₁ < (q : ℝ) := by rwa [dist_comm]
          calc dist (D m).1 z₁ ≤ dist (D m).1 (ds n) + dist (ds n) z₁ := dist_triangle _ _ _
            _ < (q : ℝ) + (q : ℝ) := add_lt_add hd1 hd2
            _ < ε := by linarith
        have hm2 : dist (D m).2 z₂ < ε := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          exact ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩
        have hm_ball : D m ∈ Metric.ball (z₁, z₂) ε := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨hm1, hm2⟩
        exact le_of_lt (hball hm_ball)
      refine mem_iUnion.mpr ⟨⟨(n, q, a, b, k), hmemJ⟩, ?_⟩
      exact ⟨Metric.mem_ball.mpr hdn, ⟨ha_hi, hb_lo⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨n, q, a, b, k⟩, hq, hab, hk⟩ ↦ ?_)
    exact h n q hq a b hab k hk

/-- Membership in `Metric.laguerreCell μ.support p` holds iff the open strict-competitor set
has zero `μ`-measure. -/
theorem mem_laguerreCell_support_iff_measure_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (p : EuclideanSpace ℝ (Fin d) × ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ Metric.laguerreCell μ.support p ↔
      μ {q | Metric.laguerreWeightPower y q < Metric.laguerreWeightPower y p} = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {q | Metric.laguerreWeightPower y q < Metric.laguerreWeightPower y p}
  have hU_open : IsOpen U := isOpen_lt (by
    change Continuous fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖y - q.1‖ ^ 2 + q.2
    fun_prop) continuous_const
  constructor
  · intro hy
    have hsub : U ⊆ μ.supportᶜ := fun q hq hsupp ↦ not_le_of_gt hq (hy q hsupp)
    exact measure_mono_null hsub μ.measure_compl_support
  · intro hU0 q hq
    by_contra! hlt
    exact (Measure.notMem_support_iff_exists.mpr ⟨U, hU_open.mem_nhds hlt, hU0⟩) hq

/-- Joint Borel measurability of `{(μ, p, y) | y ∈ Metric.laguerreCell μ.support p}`. -/
theorem measurableSet_mem_laguerreCell_support (d : ℕ) :
    MeasurableSet {t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
      t.2.2 ∈ Metric.laguerreCell t.1.support t.2.1} := by
  let ds := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d))
  let D := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d) × ℝ)
  have heq : {t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
      t.2.2 ∈ Metric.laguerreCell t.1.support t.2.1} =
      ⋂ (n : ℕ) (q : ℚ) (_ : 0 < q) (a : ℚ) (b : ℚ) (_ : a < b) (k : ℕ),
        {t | (∀ m : ℕ, D m ∈ Metric.ball (ds n) (q : ℝ) ×ˢ Set.Ioo (a : ℝ) (b : ℝ) →
          Metric.laguerreWeightPower t.2.2 (D m) ≤
            Metric.laguerreWeightPower t.2.2 t.2.1 - 1 / ((k : ℝ) + 1)) →
          t.1 (Metric.ball (ds n) (q : ℝ) ×ˢ Set.Ioo (a : ℝ) (b : ℝ)) = 0} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter, mem_laguerreCell_support_iff_measure_zero]
    exact measure_open_lt_eq_zero_iff_dense t.1 t.2.1 t.2.2
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun q ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun a ↦
    MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun k ↦ ?_
  let A := ⋂ (m : ℕ), {t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
      (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
    D m ∈ Metric.ball (ds n) (q : ℝ) ×ˢ Set.Ioo (a : ℝ) (b : ℝ) →
      Metric.laguerreWeightPower t.2.2 (D m) ≤
        Metric.laguerreWeightPower t.2.2 t.2.1 - 1 / ((k : ℝ) + 1)}
  let B := {t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
      (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
    t.1 (Metric.ball (ds n) (q : ℝ) ×ˢ Set.Ioo (a : ℝ) (b : ℝ)) = 0}
  have hAB : {t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
      (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
    (∀ m : ℕ, D m ∈ Metric.ball (ds n) (q : ℝ) ×ˢ Set.Ioo (a : ℝ) (b : ℝ) →
      Metric.laguerreWeightPower t.2.2 (D m) ≤
        Metric.laguerreWeightPower t.2.2 t.2.1 - 1 / ((k : ℝ) + 1)) →
      t.1 (Metric.ball (ds n) (q : ℝ) ×ˢ Set.Ioo (a : ℝ) (b : ℝ)) = 0} = Aᶜ ∪ B := by
    ext t; simp [A, B, imp_iff_not_or]
  rw [hAB]
  refine (MeasurableSet.iInter fun m ↦ ?_).compl.union ?_
  · by_cases hm : D m ∈ Metric.ball (ds n) (q : ℝ) ×ˢ Set.Ioo (a : ℝ) (b : ℝ)
    · simp only [hm, true_implies]
      refine measurableSet_le ?_ ?_
      · change Measurable fun t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
            (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          ‖t.2.2 - (D m).1‖ ^ 2 + (D m).2
        fun_prop
      · change Measurable fun t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
            (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          (‖t.2.2 - t.2.1.1‖ ^ 2 + t.2.1.2) - 1 / ((k : ℝ) + 1)
        fun_prop
    · simp [hm]
  · have hmS : MeasurableSet (Metric.ball (ds n) (q : ℝ) ×ˢ Set.Ioo (a : ℝ) (b : ℝ)) :=
      measurableSet_ball.prod measurableSet_Ioo
    exact (measurableSet_singleton (0 : ℝ≥0∞)).preimage
      ((Measure.measurable_coe hmS).comp measurable_fst)

/-- For a fixed `p`, `{(μ, y) | y ∈ Metric.laguerreCell μ.support p}` is Borel measurable. -/
lemma measurableSet_mem_laguerreCell_support_pair {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    MeasurableSet {q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
      q.2 ∈ Metric.laguerreCell q.1.support p} :=
  (measurableSet_mem_laguerreCell_support d).preimage
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- For `μ` supported on `ℝ^d × (0, ∞)`, `x + y ∈ C((x, h), μ.support) ↔ μ(A_{x, h, y}) = 0`. -/
theorem mem_laguerreCell_support_add_iff_measure_setA_eq_zero {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hμ : μ (Set.univ ×ˢ Set.Iic (0 : ℝ)) = 0)
    (x y : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    x + y ∈ Metric.laguerreCell μ.support (x, h) ↔ μ (setA x h y) = 0 := by
  rw [mem_laguerreCell_support_iff_measure_zero]
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {q | Metric.laguerreWeightPower (x + y) q < Metric.laguerreWeightPower (x + y) (x, h)}
  have hU_eq : U ∩ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) = setA x h y := by
    ext q
    simp only [U, mem_inter_iff, mem_ofPred_eq, Metric.laguerreWeightPower_apply,
      add_sub_cancel_left, mem_prod, mem_univ, mem_Ioi, true_and, mem_setA_iff]
    exact ⟨fun ⟨hlt, hpos⟩ ↦ ⟨hpos, by linarith⟩, fun ⟨hpos, hlt⟩ ↦ ⟨by linarith, hpos⟩⟩
  have hcompl : U \ setA x h y ⊆ Set.univ ×ˢ Set.Iic (0 : ℝ) := by
    intro q ⟨hqU, hqnA⟩
    simp only [mem_prod, mem_univ, mem_Iic, true_and]
    by_contra! hpos
    exact hqnA (hU_eq ▸ ⟨hqU, ⟨trivial, hpos⟩⟩)
  constructor
  · intro hU0
    exact measure_mono_null (hU_eq ▸ Set.inter_subset_left) hU0
  · intro hA0
    have hsub : U ⊆ setA x h y ∪ (U \ setA x h y) := fun q hq ↦ by
      by_cases hqA : q ∈ setA x h y <;> [exact Or.inl hqA; exact Or.inr ⟨hq, hqA⟩]
    exact measure_mono_null hsub (measure_union_null hA0 (measure_mono_null hcompl hμ))

/-- Support of `μ + Measure.dirac p` in a `T1Space` with open measurable sets. -/
lemma support_add_dirac {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [T1Space X]
    [OpensMeasurableSpace X] (μ : Measure X) (p : X) :
    (μ + Measure.dirac p).support = insert p μ.support := by
  rw [Measure.support_add]
  have hdir : (Measure.dirac p).support = {p} := by
    ext x
    rw [Measure.mem_support_iff_forall]
    constructor
    · intro hx
      by_contra hxp
      have hopen : IsOpen ({p}ᶜ : Set X) := isClosed_singleton.isOpen_compl
      have h0 := hx {p}ᶜ (hopen.mem_nhds hxp)
      rw [Measure.dirac_apply' _ hopen.measurableSet, Set.indicator_of_notMem (by simp)] at h0
      exact lt_irrefl 0 h0
    · rintro rfl U hU
      have hmem : x ∈ U := mem_of_mem_nhds hU
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = Measure.dirac x {x} := by
          rw [Measure.dirac_apply' _ isClosed_singleton.measurableSet]
          simp
        _ ≤ Measure.dirac x U := measure_mono (Set.singleton_subset_iff.mpr hmem)
  rw [hdir, Set.union_singleton]

/-- Pushforward of `Measure.support` under a homeomorphism. -/
lemma support_map_homeomorph {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) (μ : Measure X) :
    (μ.map e).support = e '' μ.support := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image, Measure.support_eq_forall_isOpen,
    Measure.support_eq_forall_isOpen]
  simp only [mem_ofPred_eq]
  constructor
  · intro h U hxU hU
    have hV_open : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
    have hV_mem : e x ∈ e.symm ⁻¹' U := by simpa using hxU
    have hpos := h (e.symm ⁻¹' U) hV_mem hV_open
    rwa [Measure.map_apply e.continuous.measurable hV_open.measurableSet,
      show e ⁻¹' (e.symm ⁻¹' U) = U by ext z; simp] at hpos
  · intro h V hey hV
    have hU_open : IsOpen (e ⁻¹' V) := hV.preimage e.continuous
    rw [Measure.map_apply e.continuous.measurable hV.measurableSet]
    exact h (e ⁻¹' V) hey hU_open

/-- Support of `μ.markedShift x`. -/
lemma support_markedShift {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (μ.markedShift x).support = (fun p ↦ (p.1 - x, p.2)) '' μ.support := by
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (Homeomorph.addRight (-x)).prodCongr (Homeomorph.refl ℝ)
  have he : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1 - x, p.2)) = e := by
    ext p <;> simp [e, sub_eq_add_neg]
  rw [Measure.markedShift_def, he]
  exact support_map_homeomorph e μ

/-- Translation equivariance of `Metric.laguerreCell (μ.markedShift x).support`. -/
lemma laguerreCell_support_markedShift {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    Metric.laguerreCell (μ.markedShift x).support (p.1 - x, p.2) =
      (-x) +ᵥ Metric.laguerreCell μ.support p := by
  rw [support_markedShift, Metric.laguerreCell_image_sub]

/-- Adding a Dirac point inserts that point into `Metric.laguerreCell ·.support`. -/
lemma laguerreCell_support_add_dirac {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (p q : EuclideanSpace ℝ (Fin d) × ℝ) :
    Metric.laguerreCell (μ + Measure.dirac p).support q =
      Metric.laguerreCell (insert p μ.support) q := by
  rw [support_add_dirac]

/-- For a locally finite integer-valued Borel measure on a metric space, the topological support
coincides with the set of atoms `{x | μ {x} ≠ 0}`. -/
lemma support_eq_atoms_of_isLocallyFinite_isIntegerValued {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] (hInt : μ.IsIntegerValued) :
    μ.support = {x | μ {x} ≠ 0} := by
  ext x
  simp only [mem_ofPred_eq, ne_eq]
  constructor
  · intro hx hx0
    obtain ⟨U, hU_nhds, hU_lt⟩ := μ.finiteAt_nhds x
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU_nhds
    let B (n : ℕ) : Set X := Metric.closedBall x (r / ((n : ℝ) + 1))
    have hB0 : μ (B 0) ≠ ∞ := by
      have h0 : B 0 = Metric.closedBall x r := by simp [B]
      rw [h0]
      exact ((μ.mono hrU).trans_lt hU_lt).ne
    have hB_ant : Antitone B := fun m n hmn ↦ Metric.closedBall_subset_closedBall (by gcongr)
    have hBi : ⋂ n : ℕ, B n = {x} := by
      ext z; simp only [B, mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
      constructor
      · intro hz
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (dist_pos.mpr hne) hr)
        have h1 := hz n
        have h2 : r / ((n : ℝ) + 1) < dist z x := by
          calc r / ((n : ℝ) + 1) = r * (1 / ((n : ℝ) + 1)) := by ring
            _ < r * (dist z x / r) := mul_lt_mul_of_pos_left hn hr
            _ = dist z x := by field_simp [hr.ne']
        linarith
      · rintro rfl n
        simp only [dist_self]
        positivity
    have htend : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 0) := by
      rw [← hx0, ← hBi]
      exact tendsto_measure_iInter_atTop (fun n ↦ Metric.isClosed_closedBall.nullMeasurableSet)
        hB_ant ⟨0, hB0⟩
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
    have hBN_fin : μ (B N) < ∞ :=
      lt_of_le_of_lt (μ.mono (hB_ant (Nat.zero_le N))) (lt_of_le_of_ne le_top hB0)
    obtain ⟨k, hk⟩ := hInt.exists_eq_natCast Metric.isClosed_closedBall.measurableSet hBN_fin
    have hk0 : k = 0 := by
      rw [hk] at hN
      simpa using hN
    have hBN0 : μ (B N) = 0 := by rw [hk, hk0]; simp
    have hball_open : IsOpen (Metric.ball x (r / ((N : ℝ) + 1))) := Metric.isOpen_ball
    have hball_mem : x ∈ Metric.ball x (r / ((N : ℝ) + 1)) := by
      simp only [Metric.mem_ball, dist_self]; positivity
    have hball0 : μ (Metric.ball x (r / ((N : ℝ) + 1))) = 0 :=
      measure_mono_null Metric.ball_subset_closedBall hBN0
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨Metric.ball x (r / ((N : ℝ) + 1)), hball_open.mem_nhds hball_mem, hball0⟩) hx
  · intro hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hx)
      (μ.mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- Almost surely a Poisson random measure with intensity `volume.prod Fmeas` (`Fmeas (Iic 0) = 0`)
assigns zero mass to `ℝ^d × (-∞, 0]`. -/
lemma ae_measure_upperHalf_compl_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hFsupp : Fmeas (Set.Iic 0) = 0)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, N ω (Set.univ ×ˢ Set.Iic (0 : ℝ)) = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Iic (0 : ℝ)
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Iic
  have hΛ : ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod Fmeas) S = 0 := by
    rw [Measure.prod_prod, hFsupp, mul_zero]
  have hm : Measurable fun ω ↦ N ω S := (Measure.measurable_coe hS).comp hN.measurable
  refine (lintegral_eq_zero_iff hm).mp ?_
  have hlin : ∫⁻ ω, N ω S ∂P =
      ∫⁻ ω, ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂N ω ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [lintegral_indicator hS, lintegral_one, Measure.restrict_apply_univ]
  have h1m : Measurable (S.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    (measurable_const : Measurable fun _ ↦ (1 : ℝ≥0∞)).indicator hS
  rw [hlin, hN.lintegral_lintegral_eq h1m, lintegral_indicator hS, lintegral_one,
    Measure.restrict_apply_univ, hΛ]

/-- Crystallization growth equivalence (`main.tex` Section 2.2): `y` lies in `C(p, S)` iff
some growing ball `closedBall p.1 √(t - p.2)` reaches `y` at time `t ≥ p.2` before any open
ball `ball q.1 √(max (t - q.2) 0)` (`q ∈ S \ {p}`) hits `y`. -/
theorem crystallization_iff_mem_laguerreCell {E : Type*} [NormedAddCommGroup E]
    (S : Set (E × ℝ)) (p : E × ℝ) (y : E) :
    y ∈ Metric.laguerreCell S p ↔
      ∃ t ≥ p.2, y ∈ Metric.closedBall p.1 (Real.sqrt (t - p.2)) ∧
        ∀ q ∈ S, q ≠ p → y ∉ Metric.ball q.1 (Real.sqrt (max (t - q.2) 0)) := by
  constructor
  · intro hy
    refine ⟨Metric.laguerreWeightPower y p, ?_, ?_, ?_⟩
    · simp [Metric.laguerreWeightPower_apply]
    · simp [Metric.mem_closedBall, dist_eq_norm, Metric.laguerreWeightPower_apply,
        Real.sqrt_sq (norm_nonneg _)]
    · intro q hq _ hball
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have hle := hy q hq
      simp only [Metric.laguerreWeightPower_apply] at hle hball
      rcases lt_or_ge (‖y - p.1‖ ^ 2 + p.2 - q.2) 0 with hneg | hpos
      · rw [max_eq_right hneg.le, Real.sqrt_zero] at hball
        exact absurd hball (not_lt_of_ge (norm_nonneg _))
      · rw [max_eq_left hpos] at hball
        have hsq : ‖y - q.1‖ ^ 2 < ‖y - p.1‖ ^ 2 + p.2 - q.2 := by
          calc ‖y - q.1‖ ^ 2 < Real.sqrt (‖y - p.1‖ ^ 2 + p.2 - q.2) ^ 2 :=
                pow_lt_pow_left₀ hball (norm_nonneg _) two_ne_zero
            _ = ‖y - p.1‖ ^ 2 + p.2 - q.2 := Real.sq_sqrt hpos
        linarith
  · rintro ⟨t, htp, hy_in, hy_out⟩ q hq
    by_cases hqp : q = p
    · subst hqp; exact le_rfl
    · rw [Metric.mem_closedBall, dist_eq_norm] at hy_in
      have hp_le : Metric.laguerreWeightPower y p ≤ t := by
        rw [Metric.laguerreWeightPower_apply]
        have hsq : ‖y - p.1‖ ^ 2 ≤ Real.sqrt (t - p.2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hy_in 2
        rw [Real.sq_sqrt (sub_nonneg.mpr htp)] at hsq
        linarith
      have hq_ge : t ≤ Metric.laguerreWeightPower y q := by
        have hnot := hy_out q hq hqp
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
        rcases le_total (t - q.2) 0 with hle | hge
        · simp only [Metric.laguerreWeightPower_apply]
          linarith [sq_nonneg ‖y - q.1‖]
        · have h1 : Real.sqrt (t - q.2) ≤ ‖y - q.1‖ := by simpa [max_eq_left hge] using hnot
          have h2 : t - q.2 ≤ ‖y - q.1‖ ^ 2 := by
            calc t - q.2 = Real.sqrt (t - q.2) ^ 2 := (Real.sq_sqrt hge).symm
              _ ≤ ‖y - q.1‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          simp only [Metric.laguerreWeightPower_apply]
          linarith
      exact hp_le.trans hq_ge

end ExclusionAndSupport

end Papers.arxiv_2606_02065
end
