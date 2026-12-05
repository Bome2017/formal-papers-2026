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

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Papers.arxiv_2605_05430.PlanarStripTransfer

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.Renewal.Exponential.Independence

/-!
# Planar Strip Lower-Boundary Exit Probabilities (Theorem 6)

Exact closed-form lower-boundary exit probabilities for the planar finite-velocity orthogonal random
motion in an infinite horizontal strip `ℝ × [0, L]`, together with first-jump renewal, Volterra
kernel derivative, coupled boundary-value uniqueness lemmas, and transfers to arbitrary
`IsPlanarOrthogonalProcess` realizations and `uncondPlanarProb`, formalizing Theorem 6 (`L608–664`)
of Marchione and Orsingher (`arXiv:2605.05430`) under standard Lean axioms.

## Main declarations

* `isProbabilityMeasure_equiprobBoolProb`, `integrable_nnrealExp_div`,
  `measurePreserving_planarWalkSplit`, `ae_walk_interarrivals_pos_and_tendsto`,
  `integral_planarWalkProb_split`, `measurable_planarStripExitPos_cond`,
  `measurable_canonicalPlanarStripExitTime_cond`, `stripExit_untop_and_pos_of_stay`,
  `stripExitPos_eq_of_direct_up`, `stripExitPos_eq_of_direct_down_zero`,
  `stripExitPos_eq_of_direct_down`, `integral_nnrealExp_div_Iic_eq`,
  `integral_nnrealExp_div_trunc_eq`, `integral_exp_shift_up`, `integral_exp_shift_down`,
  `continuousOn_coupled_volterra_system`, `hasDerivAt_coupled_volterra_system`,
  `eqOn_Icc_of_coupled_ode_bvp`.
* `planarStripLowerProb_one_upper`, `planarStripLowerProb_three_lower`,
  `planarStripLowerProb_zero_eq`, `planarStripLowerProb_two_eq`,
  `hasDerivAt_planarStripLowerProb_one`, `hasDerivAt_planarStripLowerProb_three`.
* `planarStripLowerProb_one`, `planarStripLowerProb_three`,
  `planarStripLowerProb_zero`, `planarStripLowerProb_two`, `planarStripLowerProbUncond_eq`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_eq_one`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_eq_three`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_eq_zero`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_eq_two`,
  `probReal_uncondPlanar_strip_lower_eq_closed`.

## Source correspondence

Formalizes Section 4 (`L608–664`) of `arXiv:2605.05430`:
* `\label{iside0}`, `\label{reducedbivpdsys}`, `\label{IMER3}`:
  `planarStripLowerProb_zero_eq`, `planarStripLowerProb_two_eq`,
  `hasDerivAt_planarStripLowerProb_one`, `hasDerivAt_planarStripLowerProb_three`,
  `planarStripLowerProb_one_upper`, `planarStripLowerProb_three_lower`.
* `\label{thm:p}`, `\label{iside1}`, `\label{iside2}`, `\label{introdu:p}`:
  `planarStripLowerProb_one`, `planarStripLowerProb_three`,
  `planarStripLowerProb_zero`, `planarStripLowerProb_two`, `planarStripLowerProbUncond_eq`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_eq_one`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_eq_three`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_eq_zero`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_eq_two`,
  `probReal_uncondPlanar_strip_lower_eq_closed`.

-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. First-Jump Renewal, Volterra Derivative, and Uniqueness Helpers -/

section StripRenewalHelpers

/-- Probability-measure instance for `equiprobBoolProb`. -/
theorem isProbabilityMeasure_equiprobBoolProb : IsProbabilityMeasure equiprobBoolProb :=
  inferInstance

/-- Integrability of `(u : ℝ) / lam` under the unit `ℝ≥0`-exponential measure. -/
theorem integrable_nnrealExp_div (lam : ℝ) :
    Integrable (fun u : ℝ≥0 ↦ (u : ℝ) / lam) (TauCeti.Probability.nnrealExpMeasure 1) := by
  have hmeas : Measurable (fun u : ℝ≥0 ↦ (u : ℝ) / lam) :=
    continuous_subtype_val.div_const lam |>.measurable
  rw [TauCeti.Probability.nnrealExpMeasure_def, integrable_map_measure hmeas.aestronglyMeasurable
    measurable_real_toNNReal.aemeasurable]
  have hid : Integrable (fun y : ℝ ↦ y) (expMeasure (1 : ℝ)) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
  refine (hid.div_const lam).congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
  simp only [Function.comp_apply, Real.coe_toNNReal x hx.le]

/-- Measure preservation of `planarWalkSplit` onto
`((nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb`. -/
theorem measurePreserving_planarWalkSplit :
    MeasurePreserving planarWalkSplit planarWalkProb
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) :=
  ⟨measurable_planarWalkSplit, map_planarWalkSplit⟩

/-- Almost everywhere positivity and nonexplosion of planar interarrival times under
`planarWalkProb`. -/
theorem ae_walk_interarrivals_pos_and_tendsto {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ z ∂planarWalkProb, (∀ n, 0 < planarInterarrivals lam z.1 n) ∧
      Tendsto (fun m ↦ ∑ i ∈ Finset.range m, planarInterarrivals lam z.1 i) atTop atTop := by
  have hmp : MeasurePreserving (Prod.fst : PlanarWalkSpace → UnitExpSpace)
      planarWalkProb unitExpProb := by
    rw [planarWalkProb_def]; exact MeasureTheory.measurePreserving_fst
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_planarInterarrivals_pos_and_tendsto hlam)]
    with z ⟨_, hpos, htend⟩
  exact ⟨hpos, htend⟩

/-- Conditioning on the first waiting time and first orthogonal turn splits expectations under
`planarWalkProb`. -/
theorem integral_planarWalkProb_split {G : ℝ≥0 → Bool → PlanarWalkSpace → ℝ}
    (hG : Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb)) :
    ∫ z, G (z.1 0) (z.2 0) (planarWalkShift z) ∂planarWalkProb =
      ∫ u : ℝ≥0, ((∫ z', G u true z' ∂planarWalkProb +
        ∫ z', G u false z' ∂planarWalkProb) / 2)
          ∂TauCeti.Probability.nnrealExpMeasure 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have : IsProbabilityMeasure equiprobBoolProb := isProbabilityMeasure_equiprobBoolProb
  have h1 : ∫ z, G (z.1 0) (z.2 0) (planarWalkShift z) ∂planarWalkProb =
      ∫ q : (ℝ≥0 × Bool) × PlanarWalkSpace, G q.1.1 q.1.2 q.2
        ∂(((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
          planarWalkProb) := by
    rw [← map_planarWalkSplit,
      integral_map measurable_planarWalkSplit.aemeasurable
        (map_planarWalkSplit ▸ hG.aestronglyMeasurable)]; rfl
  rw [h1, integral_prod _ hG, integral_prod _ hG.integral_prod_left]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [equiprobBoolProb_def, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Joint measurability of `planarStripExitPos` after one orthogonal turn. -/
theorem measurable_planarStripExitPos_cond {L c lam : ℝ} (j₀ : Fin 4)
    {fx fy : (ℝ≥0 × Bool) × PlanarWalkSpace → ℝ} (hfx : Measurable fx) (hfy : Measurable fy) :
    Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
      planarStripExitPos L c lam (fx q) (fy q) (j₀ + if q.1.2 then 1 else 3) q.2 := by
  have hm (b : Bool) : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
      planarStripExitPos L c lam (fx q) (fy q) (j₀ + if b then 1 else 3) q.2 :=
    (measurable_planarStripExitPos_uncurry L c lam _).comp ((hfx.prodMk hfy).prodMk measurable_snd)
  have heq : (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
      planarStripExitPos L c lam (fx q) (fy q) (j₀ + if q.1.2 then 1 else 3) q.2) =
      fun q ↦ if q.1.2 = true then
        planarStripExitPos L c lam (fx q) (fy q) (j₀ + if true then 1 else 3) q.2
      else planarStripExitPos L c lam (fx q) (fy q) (j₀ + if false then 1 else 3) q.2 := by
    funext ⟨⟨u, b⟩, z⟩; cases b <;> rfl
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const)
    (hm true) (hm false)

/-- Joint measurability of `canonicalPlanarStripExitTime` after one orthogonal turn. -/
theorem measurable_canonicalPlanarStripExitTime_cond {L c lam : ℝ} (j₀ : Fin 4)
    {fx fy : (ℝ≥0 × Bool) × PlanarWalkSpace → ℝ} (hfx : Measurable fx) (hfy : Measurable fy) :
    Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
      canonicalPlanarStripExitTime L c lam (fx q) (fy q) (j₀ + if q.1.2 then 1 else 3) q.2 := by
  have hm (b : Bool) : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
      canonicalPlanarStripExitTime L c lam (fx q) (fy q) (j₀ + if b then 1 else 3) q.2 :=
    (measurable_canonicalPlanarStripExitTime_uncurry L c lam _).comp
      ((hfx.prodMk hfy).prodMk measurable_snd)
  have heq : (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
      canonicalPlanarStripExitTime L c lam (fx q) (fy q)
        (j₀ + if q.1.2 then 1 else 3) q.2) =
      fun q ↦ if q.1.2 = true then
        canonicalPlanarStripExitTime L c lam (fx q) (fy q) (j₀ + if true then 1 else 3) q.2
      else
        canonicalPlanarStripExitTime L c lam (fx q) (fy q)
          (j₀ + if false then 1 else 3) q.2 := by
    funext ⟨⟨u, b⟩, z⟩; cases b <;> rfl
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const)
    (hm true) (hm false)

private lemma stripExit_shift_of_stay {L c lam x y : ℝ} {j₀ : Fin 4} {z : PlanarWalkSpace}
    (htend : Tendsto (fun m ↦ ∑ i ∈ Finset.range m, planarInterarrivals lam z.1 i) atTop atTop)
    (hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
      planarOrthoPos x y c lam j₀ t z ∈ horizontalStrip L) :
    let s₀ := planarInterarrivals lam z.1 0
    let x₁ := x + c * (planarOrthoDir j₀).1 * (s₀ : ℝ)
    let y₁ := y + c * (planarOrthoDir j₀).2 * (s₀ : ℝ)
    let j₁ := j₀ + if z.2 0 then 1 else 3
    canonicalPlanarStripExitTime L c lam x y j₀ z =
      (s₀ : WithTop ℝ≥0) + canonicalPlanarStripExitTime L c lam x₁ y₁ j₁ (planarWalkShift z) := by
  dsimp only
  set s₀ := planarInterarrivals lam z.1 0
  set x₁ := x + c * (planarOrthoDir j₀).1 * (s₀ : ℝ)
  set y₁ := y + c * (planarOrthoDir j₀).2 * (s₀ : ℝ)
  set j₁ := j₀ + if z.2 0 then 1 else 3
  set z' := planarWalkShift z
  have hshift {r : ℝ≥0} (hr : s₀ ≤ r) :
      planarOrthoPos x y c lam j₀ r z = planarOrthoPos x₁ y₁ c lam j₁ (r - s₀) z' := by
    simp only [planarOrthoPos_apply]; exact planarPosOfSeq_shift htend hr
  refine le_antisymm ?_ ?_
  · cases hB : canonicalPlanarStripExitTime L c lam x₁ y₁ j₁ z' with
    | top => rw [WithTop.add_top]; exact le_top
    | coe u =>
      have hcoe (w₀ : ℝ≥0) (hw₀ : s₀ + u < w₀) :
          canonicalPlanarStripExitTime L c lam x y j₀ z < (w₀ : WithTop ℝ≥0) := by
        have hB_lt : canonicalPlanarStripExitTime L c lam x₁ y₁ j₁ z' <
            ((w₀ - s₀ : ℝ≥0) : WithTop ℝ≥0) := by
          rw [hB]
          exact WithTop.coe_lt_coe.mpr (lt_tsub_iff_left.mpr hw₀)
        obtain ⟨d, hd_pos, hd_lt, hd_not⟩ := strictFirstExitTime_lt_iff.mp hB_lt
        have hr_not : planarOrthoPos x y c lam j₀ (s₀ + d) z ∉ horizontalStrip L := by
          rw [hshift le_self_add, add_tsub_cancel_left]; exact hd_not
        exact lt_of_le_of_lt
          (strictFirstExitTime_le_of_notMem (add_pos_of_nonneg_of_pos s₀.2 hd_pos) hr_not)
          (WithTop.coe_lt_coe.mpr (lt_tsub_iff_left.mp hd_lt))
      refine le_of_forall_gt fun w hw ↦ ?_
      cases w with
      | top => exact (hcoe (s₀ + u + 1) (lt_add_one _)).trans (WithTop.coe_lt_top _)
      | coe w₀ => exact hcoe w₀ (WithTop.coe_lt_coe.mp (by simpa [WithTop.coe_add] using hw))
  · cases hA : canonicalPlanarStripExitTime L c lam x y j₀ z with
    | top => exact le_top
    | coe r₀ =>
      have hcoe (w₀ : ℝ≥0) (hw₀ : r₀ < w₀) :
          (s₀ : WithTop ℝ≥0) + canonicalPlanarStripExitTime L c lam x₁ y₁ j₁ z' <
            (w₀ : WithTop ℝ≥0) := by
        have hA_lt : canonicalPlanarStripExitTime L c lam x y j₀ z < (w₀ : WithTop ℝ≥0) := by
          rw [hA]; exact WithTop.coe_lt_coe.mpr hw₀
        obtain ⟨r, _, hr_lt, hr_not⟩ := strictFirstExitTime_lt_iff.mp hA_lt
        have hs₀_lt : s₀ < r := not_le.mp fun hle ↦ hr_not (hstay r hle)
        have hd_not : planarOrthoPos x₁ y₁ c lam j₁ (r - s₀) z' ∉ horizontalStrip L := by
          rwa [← hshift hs₀_lt.le]
        have hB_le := strictFirstExitTime_le_of_notMem (tsub_pos_of_lt hs₀_lt) hd_not
        refine lt_of_le_of_lt (add_le_add le_rfl hB_le) ?_
        rw [← WithTop.coe_add, add_tsub_cancel_of_le hs₀_lt.le]
        exact WithTop.coe_lt_coe.mpr hr_lt
      refine le_of_forall_gt fun w hw ↦ ?_
      cases w with
      | top => exact (hcoe (r₀ + 1) (lt_add_one r₀)).trans (WithTop.coe_lt_top _)
      | coe w₀ => exact hcoe w₀ (WithTop.coe_lt_coe.mp hw)

/-- When the planar process stays in `horizontalStrip L` up to the first jump, its exit time and
exit position shift by `s₀ = planarInterarrivals lam z.1 0` and `planarWalkShift z`. -/
theorem stripExit_untop_and_pos_of_stay {L c lam x y : ℝ} {j₀ : Fin 4} {z : PlanarWalkSpace}
    (htend : Tendsto (fun m ↦ ∑ i ∈ Finset.range m, planarInterarrivals lam z.1 i) atTop atTop)
    (hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
      planarOrthoPos x y c lam j₀ t z ∈ horizontalStrip L)
    (hfin : canonicalPlanarStripExitTime L c lam
      (x + c * (planarOrthoDir j₀).1 * (planarInterarrivals lam z.1 0 : ℝ))
      (y + c * (planarOrthoDir j₀).2 * (planarInterarrivals lam z.1 0 : ℝ))
      (j₀ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤) :
    let s₀ := planarInterarrivals lam z.1 0
    let x₁ := x + c * (planarOrthoDir j₀).1 * (s₀ : ℝ)
    let y₁ := y + c * (planarOrthoDir j₀).2 * (s₀ : ℝ)
    let j₁ := j₀ + if z.2 0 then 1 else 3
    (((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0 : ℝ≥0) : ℝ) =
        (s₀ : ℝ) + ((canonicalPlanarStripExitTime L c lam x₁ y₁ j₁ (planarWalkShift z)).untopD 0) ∧
      planarStripExitPos L c lam x y j₀ z =
        planarStripExitPos L c lam x₁ y₁ j₁ (planarWalkShift z) := by
  dsimp only
  set s₀ := planarInterarrivals lam z.1 0
  set x₁ := x + c * (planarOrthoDir j₀).1 * (s₀ : ℝ)
  set y₁ := y + c * (planarOrthoDir j₀).2 * (s₀ : ℝ)
  set j₁ := j₀ + if z.2 0 then 1 else 3
  set z' := planarWalkShift z
  have hτ := stripExit_shift_of_stay (L := L) (c := c) (lam := lam) (x := x) (y := y)
    (j₀ := j₀) htend hstay
  cases hB : canonicalPlanarStripExitTime L c lam x₁ y₁ j₁ z' with
  | top => rw [hB] at hfin; exact absurd hfin (lt_irrefl _)
  | coe u =>
    have hA : canonicalPlanarStripExitTime L c lam x y j₀ z =
        ((s₀ + u : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hτ, hB, WithTop.coe_add]
    refine ⟨by rw [hA, WithTop.untopD_coe, WithTop.untopD_coe, NNReal.coe_add], ?_⟩
    simp only [planarStripExitPos_apply, hA, hB, WithTop.untopD_coe, planarOrthoPos_apply]
    rw [planarPosOfSeq_shift htend le_self_add, add_tsub_cancel_left]; rfl

/-- Direct exit through the upper boundary `y = L` when initially moving upward (`j₀ = 1`) and
the first waiting time exceeds `(L - y) / c`. -/
theorem stripExitPos_eq_of_direct_up {L c lam x y : ℝ} (hc : 0 < c)
    (hy0 : 0 ≤ y) (hyL : y ≤ L) {z : PlanarWalkSpace}
    (hhead : Real.toNNReal ((L - y) / c) < planarInterarrivals lam z.1 0) :
    canonicalPlanarStripExitTime L c lam x y 1 z =
        (Real.toNNReal ((L - y) / c) : WithTop ℝ≥0) ∧
      planarStripExitPos L c lam x y 1 z = (x, L) := by
  let t₀ : ℝ≥0 := Real.toNNReal ((L - y) / c)
  have ht₀_coe : (t₀ : ℝ) = (L - y) / c :=
    Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hyL) hc.le)
  have hτ : canonicalPlanarStripExitTime L c lam x y 1 z = (t₀ : WithTop ℝ≥0) := by
    rw [canonicalPlanarStripExitTime_apply]; refine le_antisymm ?_ ?_
    · obtain ⟨r₀, hr₀1, hr₀2⟩ := exists_between hhead
      have hnot : planarOrthoPos x y c lam 1 r₀ z ∉ horizontalStrip L := by
        rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head hr₀2.le,
          planarOrthoDir_one]
        have hgt : L < y + c * (1 : ℝ) * (r₀ : ℝ) := by
          linarith [(div_lt_iff₀' hc).mp (ht₀_coe ▸ NNReal.coe_lt_coe.mpr hr₀1)]
        exact fun h ↦ h.2.not_gt hgt
      have hle := strictFirstExitTime_le_of_notMem (lt_of_le_of_lt bot_le hr₀1) hnot
      cases hτ' : strictFirstExitTime (planarOrthoPos x y c lam 1) (horizontalStrip L) z with
      | top => rw [hτ'] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
      | coe u =>
        rw [hτ'] at hle; refine WithTop.coe_le_coe.mpr (not_lt.mp fun htu ↦ ?_)
        obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min htu hhead)
        have hnot_s : planarOrthoPos x y c lam 1 s z ∉ horizontalStrip L := by
          rw [mem_horizontalStrip, planarOrthoPos_apply,
            planarPosOfSeq_of_le_head (hs2.trans_le (min_le_right _ _)).le, planarOrthoDir_one]
          have hgt : L < y + c * (1 : ℝ) * (s : ℝ) := by
            linarith [(div_lt_iff₀' hc).mp (ht₀_coe ▸ NNReal.coe_lt_coe.mpr hs1)]
          exact fun h ↦ h.2.not_gt hgt
        have hle_s := strictFirstExitTime_le_of_notMem (lt_of_le_of_lt bot_le hs1) hnot_s
        rw [hτ', WithTop.coe_le_coe] at hle_s
        exact (hs2.trans_le (min_le_left _ _)).not_ge hle_s
    · rw [strictFirstExitTime_apply]; refine le_sInf ?_; rintro _ ⟨r, _, rfl, hr_not⟩
      refine WithTop.coe_le_coe.mpr (not_lt.mp fun hlt ↦ hr_not ?_)
      rw [mem_horizontalStrip, planarOrthoPos_apply,
        planarPosOfSeq_of_le_head (hlt.le.trans hhead.le), planarOrthoDir_one]
      have hr_le : (r : ℝ) ≤ (L - y) / c := ht₀_coe ▸ NNReal.coe_le_coe.mpr hlt.le
      exact ⟨by nlinarith [NNReal.coe_nonneg r], by linarith [(le_div_iff₀' hc).mp hr_le]⟩
  refine ⟨hτ, ?_⟩
  simp only [planarStripExitPos_apply, hτ, WithTop.untopD_coe, planarOrthoPos_apply]
  rw [planarPosOfSeq_of_le_head hhead.le, planarOrthoDir_one, ht₀_coe]
  ext <;> simp [mul_div_cancel₀ _ hc.ne']

/-- Immediate exit at `t = 0` from the lower boundary `y = 0` when initially moving downward
(`j₀ = 3`) and the first interarrival time is positive. -/
theorem stripExitPos_eq_of_direct_down_zero {L c lam x : ℝ} (hc : 0 < c)
    {z : PlanarWalkSpace} (hhead : 0 < planarInterarrivals lam z.1 0) :
    canonicalPlanarStripExitTime L c lam x 0 3 z = (0 : WithTop ℝ≥0) ∧
      planarStripExitPos L c lam x 0 3 z = (x, 0) := by
  have hτ : canonicalPlanarStripExitTime L c lam x 0 3 z = (0 : WithTop ℝ≥0) := by
    rw [canonicalPlanarStripExitTime_apply]; refine le_antisymm ?_ bot_le
    have hle_lt {t : ℝ≥0} (ht1 : 0 < t) (ht2 : t < planarInterarrivals lam z.1 0) :
        strictFirstExitTime (planarOrthoPos x 0 c lam 3) (horizontalStrip L) z ≤
          (t : WithTop ℝ≥0) :=
      strictFirstExitTime_le_of_notMem ht1 (by
        rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht2.le,
          planarOrthoDir_three]
        have hlt : 0 + c * (-1 : ℝ) * (t : ℝ) < 0 := by nlinarith [NNReal.coe_pos.mpr ht1]
        exact fun h ↦ h.1.not_gt hlt)
    cases hτ' : strictFirstExitTime (planarOrthoPos x 0 c lam 3) (horizontalStrip L) z with
    | top =>
      obtain ⟨r₀, hr₀1, hr₀2⟩ := exists_between hhead
      exact absurd (hle_lt hr₀1 hr₀2) (by rw [hτ']; exact not_le_of_gt (WithTop.coe_lt_top r₀))
    | coe u =>
      refine WithTop.coe_le_coe.mpr (not_lt.mp fun hu ↦ ?_)
      obtain ⟨r₀, hr₀1, hr₀2⟩ := exists_between (lt_min hu hhead)
      have hle := hle_lt hr₀1 (hr₀2.trans_le (min_le_right _ _))
      rw [hτ', WithTop.coe_le_coe] at hle
      exact (hr₀2.trans_le (min_le_left _ _)).not_ge hle
  refine ⟨hτ, ?_⟩
  simp only [planarStripExitPos_apply, hτ, WithTop.untopD_zero, planarOrthoPos_apply,
    planarPosOfSeq_zero]

/-- Direct exit through the lower boundary `y = 0` when initially moving downward (`j₀ = 3`) and
the first waiting time exceeds `y / c` (with `0 < y ≤ L`). -/
theorem stripExitPos_eq_of_direct_down {L c lam x y : ℝ} (hc : 0 < c)
    (hy0 : 0 < y) (hyL : y ≤ L) {z : PlanarWalkSpace}
    (hhead : Real.toNNReal (y / c) < planarInterarrivals lam z.1 0) :
    canonicalPlanarStripExitTime L c lam x y 3 z =
        (Real.toNNReal (y / c) : WithTop ℝ≥0) ∧
      planarStripExitPos L c lam x y 3 z = (x, 0) := by
  let t₀ : ℝ≥0 := Real.toNNReal (y / c)
  have ht₀_coe : (t₀ : ℝ) = y / c := Real.coe_toNNReal _ (div_nonneg hy0.le hc.le)
  have hτ : canonicalPlanarStripExitTime L c lam x y 3 z = (t₀ : WithTop ℝ≥0) := by
    rw [canonicalPlanarStripExitTime_apply]; refine le_antisymm ?_ ?_
    · obtain ⟨r₀, hr₀1, hr₀2⟩ := exists_between hhead
      have hnot : planarOrthoPos x y c lam 3 r₀ z ∉ horizontalStrip L := by
        rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head hr₀2.le,
          planarOrthoDir_three]
        have hlt : y + c * (-1 : ℝ) * (r₀ : ℝ) < 0 := by
          linarith [(div_lt_iff₀' hc).mp (ht₀_coe ▸ NNReal.coe_lt_coe.mpr hr₀1)]
        exact fun h ↦ h.1.not_gt hlt
      have hle := strictFirstExitTime_le_of_notMem (lt_of_le_of_lt bot_le hr₀1) hnot
      cases hτ' : strictFirstExitTime (planarOrthoPos x y c lam 3) (horizontalStrip L) z with
      | top => rw [hτ'] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
      | coe u =>
        rw [hτ'] at hle; refine WithTop.coe_le_coe.mpr (not_lt.mp fun htu ↦ ?_)
        obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min htu hhead)
        have hnot_s : planarOrthoPos x y c lam 3 s z ∉ horizontalStrip L := by
          rw [mem_horizontalStrip, planarOrthoPos_apply,
            planarPosOfSeq_of_le_head (hs2.trans_le (min_le_right _ _)).le, planarOrthoDir_three]
          have hlt : y + c * (-1 : ℝ) * (s : ℝ) < 0 := by
            linarith [(div_lt_iff₀' hc).mp (ht₀_coe ▸ NNReal.coe_lt_coe.mpr hs1)]
          exact fun h ↦ h.1.not_gt hlt
        have hle_s := strictFirstExitTime_le_of_notMem (lt_of_le_of_lt bot_le hs1) hnot_s
        rw [hτ', WithTop.coe_le_coe] at hle_s
        exact (hs2.trans_le (min_le_left _ _)).not_ge hle_s
    · rw [strictFirstExitTime_apply]; refine le_sInf ?_; rintro _ ⟨r, _, rfl, hr_not⟩
      refine WithTop.coe_le_coe.mpr (not_lt.mp fun hlt ↦ hr_not ?_)
      rw [mem_horizontalStrip, planarOrthoPos_apply,
        planarPosOfSeq_of_le_head (hlt.le.trans hhead.le), planarOrthoDir_three]
      have hr_le : (r : ℝ) ≤ y / c := ht₀_coe ▸ NNReal.coe_le_coe.mpr hlt.le
      exact ⟨by linarith [(le_div_iff₀' hc).mp hr_le], by nlinarith [NNReal.coe_nonneg r]⟩
  refine ⟨hτ, ?_⟩
  simp only [planarStripExitPos_apply, hτ, WithTop.untopD_coe, planarOrthoPos_apply]
  rw [planarPosOfSeq_of_le_head hhead.le, planarOrthoDir_three, ht₀_coe]
  ext <;> simp [mul_div_cancel₀ _ hc.ne']

/-- Rewrites an `ℝ≥0`-exponential expectation truncated at `T ≥ 0` as an interval integral on
`0..T`. -/
theorem integral_nnrealExp_div_Iic_eq {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) (g : ℝ → ℝ) :
    ∫ u : ℝ≥0, (Set.Iic T).indicator g ((u : ℝ) / lam)
        ∂TauCeti.Probability.nnrealExpMeasure 1 =
      ∫ s in (0 : ℝ)..T, (lam * Real.exp (-(lam * s))) * g s := by
  rw [integral_nnrealExp_div_eq hlam]
  have hind : (fun s : ℝ ↦ (lam * Real.exp (-(lam * s))) • (Set.Iic T).indicator g s) =
      (Set.Iic T).indicator (fun s : ℝ ↦ (lam * Real.exp (-(lam * s))) * g s) := by
    funext s; simp only [Set.indicator_apply, smul_eq_mul]; split_ifs <;> ring
  rw [hind, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hT]

/-- Rewrites the truncated renewal expectation `∫ (if u/λ ≤ T then u/λ + g(u/λ) else T)` as
`∫ s in 0..T, λ exp(-λ s) (g s + 1/λ)`. -/
theorem integral_nnrealExp_div_trunc_eq {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (g : ℝ → ℝ) (hg_meas : Measurable g) (B : ℝ) (hg_bound : ∀ s ∈ Set.Icc 0 T, |g s| ≤ B) :
    ∫ u : ℝ≥0, (if (u : ℝ) / lam ≤ T then (u : ℝ) / lam + g ((u : ℝ) / lam) else T)
        ∂TauCeti.Probability.nnrealExpMeasure 1 =
      ∫ s in (0 : ℝ)..T, (lam * Real.exp (-(lam * s))) * (g s + 1 / lam) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hsplit : ∀ u : ℝ≥0, (if (u : ℝ) / lam ≤ T then (u : ℝ) / lam + g ((u : ℝ) / lam) else T) =
      (Set.Iic T).indicator (fun s ↦ s) ((u : ℝ) / lam) +
        ((if T < (u : ℝ) / lam then T else 0) +
          (Set.Iic T).indicator g ((u : ℝ) / lam)) := by
    intro u; simp only [Set.indicator, mem_Iic]; split_ifs <;> linarith
  have hint_id : Integrable (fun u : ℝ≥0 ↦ (Set.Iic T).indicator (fun s ↦ s) ((u : ℝ) / lam))
      (TauCeti.Probability.nnrealExpMeasure 1) := by
    refine Integrable.of_bound
      ((measurable_id.indicator measurableSet_Iic).comp (by fun_prop)).aestronglyMeasurable T
      (Eventually.of_forall fun u ↦ ?_)
    by_cases hm : (u : ℝ) / lam ∈ Set.Iic T
    · rw [Set.indicator_of_mem hm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hm
    · simp [Set.indicator_of_notMem hm, hT]
  have hint_tail : Integrable (fun u : ℝ≥0 ↦ if T < (u : ℝ) / lam then T else 0)
      (TauCeti.Probability.nnrealExpMeasure 1) := by
    refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const).aestronglyMeasurable T (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> linarith
  have hint_g : Integrable (fun u : ℝ≥0 ↦ (Set.Iic T).indicator g ((u : ℝ) / lam))
      (TauCeti.Probability.nnrealExpMeasure 1) := by
    refine Integrable.of_bound
      ((hg_meas.indicator measurableSet_Iic).comp (by fun_prop)).aestronglyMeasurable (max B 0)
      (Eventually.of_forall fun u ↦ ?_)
    by_cases hm : (u : ℝ) / lam ∈ Set.Iic T
    · rw [Set.indicator_of_mem hm, Real.norm_eq_abs]
      exact (hg_bound _ ⟨by positivity, hm⟩).trans (le_max_left _ _)
    · simp [Set.indicator_of_notMem hm]
  have hint_tail_g : Integrable (fun u : ℝ≥0 ↦
      (if T < (u : ℝ) / lam then T else 0) + (Set.Iic T).indicator g ((u : ℝ) / lam))
      (TauCeti.Probability.nnrealExpMeasure 1) := hint_tail.add hint_g
  rw [integral_congr_ae (Eventually.of_forall hsplit),
    integral_add hint_id hint_tail_g, integral_add hint_tail hint_g,
    integral_nnrealExp_div_Iic_eq hlam hT (fun s ↦ s), integral_nnrealExp_div_Iic_eq hlam hT g]
  have htail_val : ∫ u : ℝ≥0, (if T < (u : ℝ) / lam then T else 0)
      ∂TauCeti.Probability.nnrealExpMeasure 1 = T * Real.exp (-(lam * T)) := by
    have hms : MeasurableSet {u : ℝ≥0 | T < (u : ℝ) / lam} :=
      measurableSet_Ioi.preimage (by fun_prop : Measurable fun u : ℝ≥0 ↦ (u : ℝ) / lam)
    have hind : (fun u : ℝ≥0 ↦ if T < (u : ℝ) / lam then T else 0) =
        {u : ℝ≥0 | T < (u : ℝ) / lam}.indicator (fun _ ↦ T) := by ext u; simp [Set.indicator]
    rw [hind, integral_indicator_const T hms, smul_eq_mul, probReal_nnrealExp_div_gt hlam hT]; ring
  have hid_val : ∫ s in (0 : ℝ)..T, (lam * Real.exp (-(lam * s))) * s =
      (1 - Real.exp (-(lam * T))) / lam - T * Real.exp (-(lam * T)) := by
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
      ← integral_mul_exp_Ioo hlam hT]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  have hint_c : IntervalIntegrable
      (fun s ↦ (lam * Real.exp (-(lam * s))) * (1 / lam)) volume 0 T :=
    (by fun_prop : Continuous fun s ↦ (lam * Real.exp (-(lam * s))) * (1 / lam)).intervalIntegrable
      0 T
  have hconst_val : ∫ s in (0 : ℝ)..T, (lam * Real.exp (-(lam * s))) * (1 / lam) =
      (1 - Real.exp (-(lam * T))) / lam := by
    have hd (s : ℝ) : HasDerivAt (fun t ↦ -Real.exp (-(lam * t)) / lam)
        ((lam * Real.exp (-(lam * s))) * (1 / lam)) s := by
      have hlin : HasDerivAt (fun t ↦ -(lam * t)) (-lam) s :=
        (((hasDerivAt_id s).const_mul lam).neg).congr_deriv (by ring)
      convert (hlin.exp.neg.div_const lam) using 1; field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint_c]
    simp; ring
  have hint_g_int :
      IntervalIntegrable (fun s ↦ (lam * Real.exp (-(lam * s))) * g s) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    refine Integrable.of_bound
      ((by fun_prop : Measurable fun s : ℝ ↦ lam * Real.exp (-(lam * s))).mul
        hg_meas).aestronglyMeasurable.restrict (lam * max B 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hlam (Real.exp_pos _))]
    refine mul_le_mul ?_ ((hg_bound s hs).trans (le_max_left _ _)) (abs_nonneg _) hlam.le
    exact mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
  rw [htail_val, hid_val, ← add_assoc, sub_add_cancel, ← hconst_val, add_comm,
    ← intervalIntegral.integral_add hint_g_int hint_c]
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Change of variables `w = y + c s` in the upward exponential renewal integral. -/
theorem integral_exp_shift_up {L c lam y : ℝ} (hc : 0 < c) (F : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..((L - y) / c), (lam * Real.exp (-(lam * s))) * F (y + c * s) =
      ∫ v in y..L, ((lam / c) * Real.exp (-(lam / c) * (v - y))) * F v := by
  have hcov := intervalIntegral.integral_comp_mul_add
    (fun v : ℝ ↦ ((lam / c) * Real.exp (-(lam / c) * (v - y))) * F v) hc.ne' y
    (a := 0) (b := (L - y) / c)
  have hend : c * ((L - y) / c) + y = L := by field_simp [hc.ne']; ring
  rw [mul_zero, zero_add, hend, smul_eq_mul] at hcov
  have hmul : ∫ s in (0 : ℝ)..((L - y) / c), (lam * Real.exp (-(lam * s))) * F (y + c * s) =
      c * ∫ s in (0 : ℝ)..((L - y) / c),
        ((lam / c) * Real.exp (-(lam / c) * (c * s + y - y))) * F (c * s + y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (-(lam * s)) = Real.exp (-(lam / c) * (c * s + y - y)) := by
      congr 1; field_simp [hc.ne']; ring
    rw [hexp, add_comm y (c * s)]; field_simp [hc.ne']
  rw [hmul, hcov, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Change of variables `w = y - c s` in the downward exponential renewal integral. -/
theorem integral_exp_shift_down {c lam y : ℝ} (hc : 0 < c) (F : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..(y / c), (lam * Real.exp (-(lam * s))) * F (y - c * s) =
      ∫ v in (0 : ℝ)..y, ((lam / c) * Real.exp (-(lam / c) * (y - v))) * F v := by
  have hcov := intervalIntegral.integral_comp_mul_add
    (fun v : ℝ ↦ ((lam / c) * Real.exp (-(lam / c) * (y - v))) * F v)
    (neg_ne_zero.mpr hc.ne') y (a := 0) (b := y / c)
  have hstart : -c * (y / c) + y = 0 := by field_simp [hc.ne']; ring
  rw [mul_zero, zero_add, hstart, intervalIntegral.integral_symm 0 y, smul_eq_mul,
    inv_neg, neg_mul] at hcov
  have hcov' : ∫ x in (0 : ℝ)..(y / c),
      ((lam / c) * Real.exp (-(lam / c) * (y - (-c * x + y)))) * F (-c * x + y) =
      c⁻¹ * ∫ x in (0 : ℝ)..y, ((lam / c) * Real.exp (-(lam / c) * (y - x))) * F x := by
    simpa [neg_mul, neg_neg] using hcov
  have hmul : ∫ s in (0 : ℝ)..(y / c), (lam * Real.exp (-(lam * s))) * F (y - c * s) =
      c * ∫ s in (0 : ℝ)..(y / c),
        ((lam / c) * Real.exp (-(lam / c) * (y - (-c * s + y)))) * F (-c * s + y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (-(lam * s)) = Real.exp (-(lam / c) * (y - (-c * s + y))) := by
      congr 1; field_simp [hc.ne']; ring
    rw [hexp, sub_eq_add_neg y (c * s), add_comm y (-(c * s)), neg_mul]; field_simp [hc.ne']
  rw [hmul, hcov', ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Continuity on `[0, L]` of bounded measurable solutions to the coupled upward/downward Volterra
renewal integral system. -/
theorem continuousOn_coupled_volterra_system {L k a b B : ℝ}
    {f₁ f₃ : ℝ → ℝ} (hm₁ : Measurable f₁) (hm₃ : Measurable f₃)
    (hb₁ : ∀ v ∈ Set.Icc 0 L, |f₁ v| ≤ B) (hb₃ : ∀ v ∈ Set.Icc 0 L, |f₃ v| ≤ B)
    (heq₁ : ∀ v ∈ Set.Icc 0 L,
      f₁ v = ∫ w in v..L, k * Real.exp (-k * (w - v)) * ((f₁ w + f₃ w) / 2 + b))
    (heq₃ : ∀ v ∈ Set.Icc 0 L,
      f₃ v = a * Real.exp (-k * v) +
        ∫ w in (0 : ℝ)..v, k * Real.exp (-k * (v - w)) * ((f₁ w + f₃ w) / 2 + b)) :
    ContinuousOn f₁ (Set.Icc 0 L) ∧ ContinuousOn f₃ (Set.Icc 0 L) := by
  let g : ℝ → ℝ := fun w ↦ (f₁ w + f₃ w) / 2 + b
  have hg_meas : Measurable g := ((hm₁.add hm₃).div_const 2).add measurable_const
  have hg_int : IntegrableOn g (Set.Icc 0 L) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable.restrict (B + |b|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
    dsimp only [g]; rw [Real.norm_eq_abs]
    calc |(f₁ w + f₃ w) / 2 + b| ≤ |(f₁ w + f₃ w) / 2| + |b| := abs_add_le _ _
      _ ≤ (|f₁ w| + |f₃ w|) / 2 + |b| := by
          rw [abs_div, abs_two]; gcongr; exact abs_add_le _ _
      _ ≤ B + |b| := by linarith [hb₁ w hw, hb₃ w hw]
  refine ⟨(continuousOn_expKernelRight (E := ℝ) (k := k) hg_int).congr fun v hv ↦ by
      simpa [g, smul_eq_mul] using heq₁ v hv, ?_⟩
  have hbase : ContinuousOn (fun v : ℝ ↦ a * Real.exp (-k * v)) (Set.Icc 0 L) := by fun_prop
  exact (hbase.add (continuousOn_expKernelLeft (E := ℝ) (k := k) hg_int)).congr fun v hv ↦ by
    simpa [g, smul_eq_mul] using heq₃ v hv

/-- Interior differentiability on `(0, L)` for bounded measurable solutions to the coupled
upward/downward Volterra renewal integral system. -/
theorem hasDerivAt_coupled_volterra_system {L k a b B y : ℝ}
    (hy : y ∈ Set.Ioo 0 L) {f₁ f₃ : ℝ → ℝ} (hm₁ : Measurable f₁) (hm₃ : Measurable f₃)
    (hb₁ : ∀ v ∈ Set.Icc 0 L, |f₁ v| ≤ B) (hb₃ : ∀ v ∈ Set.Icc 0 L, |f₃ v| ≤ B)
    (heq₁ : ∀ v ∈ Set.Icc 0 L,
      f₁ v = ∫ w in v..L, k * Real.exp (-k * (w - v)) * ((f₁ w + f₃ w) / 2 + b))
    (heq₃ : ∀ v ∈ Set.Icc 0 L,
      f₃ v = a * Real.exp (-k * v) +
        ∫ w in (0 : ℝ)..v, k * Real.exp (-k * (v - w)) * ((f₁ w + f₃ w) / 2 + b)) :
    HasDerivAt f₁ (k * (f₁ y - f₃ y) / 2 - k * b) y ∧
      HasDerivAt f₃ (k * (f₁ y - f₃ y) / 2 + k * b) y := by
  let g : ℝ → ℝ := fun w ↦ (f₁ w + f₃ w) / 2 + b
  obtain ⟨hcont₁, hcont₃⟩ := continuousOn_coupled_volterra_system hm₁ hm₃ hb₁ hb₃ heq₁ heq₃
  have hg_cont : ContinuousOn g (Set.Icc 0 L) :=
    ((hcont₁.add hcont₃).div_const 2).add continuousOn_const
  have hy_mem : y ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self hy
  have hd₁ : HasDerivAt f₁ (k * (f₁ y - g y)) y := by
    have hd := hasDerivAt_expKernelRight (E := ℝ) (k := k) hg_cont hy
    have hev : (fun t ↦ ∫ w in t..L, (k * Real.exp (-k * (w - t))) • g w) =ᶠ[𝓝 y] f₁ := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
      simpa [g, smul_eq_mul] using (heq₁ v (Set.Ioo_subset_Icc_self hv)).symm
    have hd' := hd.congr_of_eventuallyEq hev.symm
    refine hd'.congr_deriv ?_
    have hy1 : f₁ y = ∫ w in y..L, k * Real.exp (-k * (w - y)) * ((f₁ w + f₃ w) / 2 + b) :=
      heq₁ y hy_mem
    dsimp only [g]; simp only [smul_eq_mul]
    congr 2; rw [hy1]
  have hd₃ : HasDerivAt f₃ (-k * (f₃ y - g y)) y := by
    have hbase : HasDerivAt (fun t : ℝ ↦ a * Real.exp (-k * t))
        (-k * (a * Real.exp (-k * y))) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -k * t) (-k) y := by
        simpa using ((hasDerivAt_id y).const_mul (-k))
      convert (hlin.exp.const_mul a) using 1; ring
    have hk_der := hasDerivAt_expKernelLeft (E := ℝ) (k := k) hg_cont hy
    have hev : (fun t ↦ a * Real.exp (-k * t) +
        ∫ w in (0 : ℝ)..t, (k * Real.exp (-k * (t - w))) • g w) =ᶠ[𝓝 y] f₃ := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
      simpa [g, smul_eq_mul] using (heq₃ v (Set.Ioo_subset_Icc_self hv)).symm
    have hsum := (hbase.add hk_der).congr_of_eventuallyEq hev.symm
    refine hsum.congr_deriv ?_
    have hy3 : f₃ y = a * Real.exp (-k * y) +
        ∫ w in (0 : ℝ)..y, k * Real.exp (-k * (y - w)) * ((f₁ w + f₃ w) / 2 + b) :=
      heq₃ y hy_mem
    have hint_eq : ∫ w in (0 : ℝ)..y, k * Real.exp (-k * (y - w)) * ((f₁ w + f₃ w) / 2 + b) =
        ∫ w in (0 : ℝ)..y, (k * Real.exp (-k * (y - w))) • g w :=
      intervalIntegral.integral_congr fun w _ ↦ by dsimp only [g]; simp only [smul_eq_mul]
    rw [hy3, hint_eq]; simp only [smul_eq_mul]; ring
  refine ⟨hd₁.congr_deriv ?_, hd₃.congr_deriv ?_⟩
  · dsimp only [g]; ring
  · dsimp only [g]; ring

private lemma eqOn_Icc_of_hasDerivAt_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ u ∈ Set.Ioo a b, HasDerivAt f 0 u) :
    ∀ y ∈ Set.Icc a b, f y = f a := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hay
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hay
      (hfc.mono (Set.Icc_subset_Icc_right hy.2))
      (fun u hu ↦ hfd u ⟨hu.1, hu.2.trans_le hy.2⟩)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hay.ne'))

/-- Uniqueness on `[0, L]` for the coupled linear ODE boundary value problem
`f₁' = γ (f₁ - f₃) - β`, `f₃' = γ (f₁ - f₃) + β` with `γ > 0`, `L > 0`, and boundary data at `L`
for `f₁` and at `0` for `f₃`. -/
theorem eqOn_Icc_of_coupled_ode_bvp {L γ β : ℝ} (hL : 0 < L) (hγ : 0 < γ)
    {f₁ f₃ g₁ g₃ : ℝ → ℝ}
    (hf₁c : ContinuousOn f₁ (Set.Icc 0 L)) (hf₃c : ContinuousOn f₃ (Set.Icc 0 L))
    (hg₁c : ContinuousOn g₁ (Set.Icc 0 L)) (hg₃c : ContinuousOn g₃ (Set.Icc 0 L))
    (hbc₁ : f₁ L = g₁ L) (hbc₃ : f₃ 0 = g₃ 0)
    (hdf₁ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt f₁ (γ * (f₁ y - f₃ y) - β) y)
    (hdg₁ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt g₁ (γ * (g₁ y - g₃ y) - β) y)
    (hdf₃ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt f₃ (γ * (f₁ y - f₃ y) + β) y)
    (hdg₃ : ∀ y ∈ Set.Ioo 0 L, HasDerivAt g₃ (γ * (g₁ y - g₃ y) + β) y) :
    ∀ y ∈ Set.Icc 0 L, f₁ y = g₁ y ∧ f₃ y = g₃ y := by
  let d₁ : ℝ → ℝ := fun y ↦ f₁ y - g₁ y
  let d₃ : ℝ → ℝ := fun y ↦ f₃ y - g₃ y
  have hd₁c : ContinuousOn d₁ (Set.Icc 0 L) := hf₁c.sub hg₁c
  have hd₃c : ContinuousOn d₃ (Set.Icc 0 L) := hf₃c.sub hg₃c
  have hd₁_der (y : ℝ) (hy : y ∈ Set.Ioo 0 L) : HasDerivAt d₁ (γ * (d₁ y - d₃ y)) y := by
    convert (hdf₁ y hy).sub (hdg₁ y hy) using 1; dsimp only [d₁, d₃]; ring
  have hd₃_der (y : ℝ) (hy : y ∈ Set.Ioo 0 L) : HasDerivAt d₃ (γ * (d₁ y - d₃ y)) y := by
    convert (hdf₃ y hy).sub (hdg₃ y hy) using 1; dsimp only [d₁, d₃]; ring
  have hdiff_const : ∀ y ∈ Set.Icc 0 L, d₁ y - d₃ y = d₁ 0 - d₃ 0 :=
    eqOn_Icc_of_hasDerivAt_eq_zero (hd₁c.sub hd₃c) fun u hu ↦ by
      convert (hd₁_der u hu).sub (hd₃_der u hu) using 1; ring
  have hd₃_zero : d₃ 0 = 0 := sub_eq_zero.mpr hbc₃
  have hd₁_lin : ∀ y ∈ Set.Icc 0 L, d₁ y = d₁ 0 * (1 + γ * y) := by
    intro y hy
    have hc := eqOn_Icc_of_hasDerivAt_eq_zero
      (hd₁c.sub (by fun_prop : ContinuousOn (fun t : ℝ ↦ γ * d₁ 0 * t) (Set.Icc 0 L)))
      (fun u hu ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ γ * d₁ 0 * t) (γ * d₁ 0) u := by
          simpa using ((hasDerivAt_id u).const_mul (γ * d₁ 0))
        convert (hd₁_der u hu).sub hlin using 1
        have hdu := hdiff_const u (Set.Ioo_subset_Icc_self hu)
        rw [hd₃_zero, sub_zero] at hdu; rw [hdu]; ring) y hy
    simp only [Pi.sub_apply, mul_zero, sub_zero] at hc; linarith
  have hd₁_zero : d₁ 0 = 0 := by
    have hL_eq := hd₁_lin L ⟨hL.le, le_rfl⟩
    have hd₁L : d₁ L = 0 := sub_eq_zero.mpr hbc₁
    rw [hd₁L] at hL_eq
    exact (mul_eq_zero.mp hL_eq.symm).resolve_right (by positivity)
  intro y hy
  have hy1 : d₁ y = 0 := by rw [hd₁_lin y hy, hd₁_zero, zero_mul]
  have hy3 : d₃ y = 0 := by
    have hdu := hdiff_const y hy; rw [hd₃_zero, hd₁_zero, hy1] at hdu; linarith
  exact ⟨sub_eq_zero.mp hy1, sub_eq_zero.mp hy3⟩

end StripRenewalHelpers

/-! ### 2. Lower-Boundary Exit Probabilities from the Horizontal Strip (Theorem 6) -/

section PlanarStripLowerProbTheorems

private lemma integrable_lowerProb_kernel (G : ℝ≥0 → Bool → PlanarWalkSpace → ℝ)
    (hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
    (hb : ∀ q : (ℝ≥0 × Bool) × PlanarWalkSpace, ‖G q.1.1 q.1.2 q.2‖ ≤ 1) :
    Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have : IsProbabilityMeasure equiprobBoolProb := isProbabilityMeasure_equiprobBoolProb
  exact Integrable.of_bound hGm.aestronglyMeasurable 1 (Eventually.of_forall hb)

private lemma ae_shift_stripExitTime_lt_top_of_cond {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (j₀ : Fin 4) {fx fy : ℝ≥0 → ℝ} (hfx : Measurable fx) (hfy : Measurable fy)
    {P : ℝ≥0 → Prop} (hPm : MeasurableSet {u : ℝ≥0 | P u})
    (hfy_mem : ∀ u : ℝ≥0, P u → fy u ∈ Set.Icc 0 L) :
    ∀ᵐ z ∂planarWalkProb, P (z.1 0) →
      canonicalPlanarStripExitTime L c lam
        (fx (z.1 0)) (fy (z.1 0)) (j₀ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
  have hae_fin : ∀ᵐ q ∂(((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
      planarWalkProb),
      P q.1.1 →
      canonicalPlanarStripExitTime L c lam
        (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤ := by
    have hms_fin : MeasurableSet {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
        P q.1.1 →
        canonicalPlanarStripExitTime L c lam
          (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} := by
      have heq : {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
          P q.1.1 →
          canonicalPlanarStripExitTime L c lam
            (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} =
          {q : (ℝ≥0 × Bool) × PlanarWalkSpace | P q.1.1}ᶜ ∪
          {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
            canonicalPlanarStripExitTime L c lam
              (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} := by
        ext q; simp [imp_iff_not_or]
      rw [heq]
      exact (hPm.preimage (measurable_fst.comp measurable_fst)).compl.union
        (measurableSet_lt (measurable_canonicalPlanarStripExitTime_cond j₀
          (hfx.comp (measurable_fst.comp measurable_fst))
          (hfy.comp (measurable_fst.comp measurable_fst))) measurable_const)
    rw [Measure.ae_prod_iff_ae_ae hms_fin]
    refine Eventually.of_forall fun ⟨u, b⟩ ↦ ?_
    dsimp only
    by_cases hu : P u
    · filter_upwards [ae_canonicalPlanarStripExitTime_lt_top hL hc hlam
        (j₀ + if b then 1 else 3) (fx u) (hfy_mem u hu)] with z' hz' _
      exact hz'
    · exact Eventually.of_forall fun _ h ↦ absurd h hu
  have hpre := measurePreserving_planarWalkSplit.quasiMeasurePreserving.ae hae_fin
  filter_upwards [hpre] with z hz hp
  have hs1 : (planarWalkSplit z).1.1 = z.1 0 := rfl
  have hs2 : (planarWalkSplit z).1.2 = z.2 0 := rfl
  have hs3 : (planarWalkSplit z).2 = planarWalkShift z := rfl
  rw [hs1, hs2, hs3] at hz
  exact hz hp

private lemma lowerProb_eq_integral_ind {L c lam : ℝ} (j₀ : Fin 4) (y : ℝ) :
    planarStripLowerProb L c lam j₀ 0 y =
      ∫ z, {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y j₀ z).2 = 0}.indicator
        (fun _ ↦ (1 : ℝ)) z ∂planarWalkProb := by
  have hS : MeasurableSet {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y j₀ z).2 = 0} :=
    (measurable_snd.comp (measurable_planarStripExitPos L c lam 0 y j₀)) (measurableSet_singleton 0)
  rw [planarStripLowerProb_apply, integral_indicator_const 1 hS, smul_eq_mul, mul_one]

/-- Upper-boundary condition `p₁(x, L) = 0` (`\label{IMER3}`). -/
theorem planarStripLowerProb_one_upper {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) :
    planarStripLowerProb L c lam 1 x L = 0 := by
  rw [planarStripLowerProb_independent_x L c lam 1 x 0 L, planarStripLowerProb_apply]
  have hae : ∀ᵐ z ∂planarWalkProb,
      z ∉ {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 L 1 z).2 = 0} := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam] with z ⟨hpos, _⟩
    have hhead : Real.toNNReal ((L - L) / c) < planarInterarrivals lam z.1 0 := by
      simpa using hpos 0
    have hpos_eq := (stripExitPos_eq_of_direct_up (x := 0) hc hL.le le_rfl hhead).2
    simp [hpos_eq, hL.ne']
  have hset : {a : PlanarWalkSpace |
      ¬a ∉ {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 L 1 z).2 = 0}} =
      {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 L 1 z).2 = 0} := by ext; simp
  rw [measureReal_def, ← hset, ae_iff.mp hae, ENNReal.toReal_zero]

/-- Lower-boundary condition `p₃(x, 0) = 1` (`\label{IMER3}`). -/
theorem planarStripLowerProb_three_lower {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) :
    planarStripLowerProb L c lam 3 x 0 = 1 := by
  rw [planarStripLowerProb_independent_x L c lam 3 x 0 0, planarStripLowerProb_apply]
  have hae : ∀ᵐ z ∂planarWalkProb,
      z ∈ {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 0 3 z).2 = 0} := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam] with z ⟨hpos, _⟩
    have hpos_eq := (stripExitPos_eq_of_direct_down_zero (L := L) (x := 0) hc (hpos 0)).2
    simp [hpos_eq]
  have hmeas : MeasurableSet
      {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 0 3 z).2 = 0} :=
    (measurable_snd.comp (measurable_planarStripExitPos L c lam 0 0 3)) (measurableSet_singleton 0)
  have hcompl : planarWalkProb {z : PlanarWalkSpace |
      (planarStripExitPos L c lam 0 0 3 z).2 = 0}ᶜ = 0 := ae_iff.mp hae
  have h1 : planarWalkProb {z : PlanarWalkSpace |
      (planarStripExitPos L c lam 0 0 3 z).2 = 0} = 1 := by
    have hc' := measure_compl hmeas (measure_ne_top planarWalkProb _)
    rw [hcompl, measure_univ] at hc'
    exact prob_le_one.antisymm (tsub_eq_zero_iff_le.mp hc'.symm)
  rw [measureReal_def, h1, ENNReal.toReal_one]

private lemma planarStripLowerProb_horiz_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {j₀ : Fin 4} (hj : j₀ = 0 ∨ j₀ = 2) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam j₀ 0 y =
      (planarStripLowerProb L c lam 1 0 y + planarStripLowerProb L c lam 3 0 y) / 2 := by
  let S := {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y j₀ z).2 = 0}
  have hind : planarStripLowerProb L c lam j₀ 0 y =
      ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂planarWalkProb :=
    lowerProb_eq_integral_ind j₀ y
  let fx : ℝ≥0 → ℝ := fun u ↦ 0 + c * (planarOrthoDir j₀).1 * ((u : ℝ) / lam)
  let fy : ℝ≥0 → ℝ := fun u ↦ y + c * (planarOrthoDir j₀).2 * ((u : ℝ) / lam)
  have hfxm : Measurable fx := by fun_prop
  have hfym : Measurable fy := by fun_prop
  let G : ℝ≥0 → Bool → PlanarWalkSpace → ℝ := fun u b z' ↦
    {z : PlanarWalkSpace |
      (planarStripExitPos L c lam (fx u) (fy u) (j₀ + if b then 1 else 3) z).2 = 0}.indicator
      (fun _ ↦ (1 : ℝ)) z'
  have hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2 := by
    let T : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) :=
      {q | (planarStripExitPos L c lam (fx q.1.1) (fy q.1.1)
        (j₀ + if q.1.2 then 1 else 3) q.2).2 = 0}
    have hTm : MeasurableSet T :=
      (measurable_snd.comp (measurable_planarStripExitPos_cond j₀
        (hfxm.comp (measurable_fst.comp measurable_fst))
        (hfym.comp (measurable_fst.comp measurable_fst)))) (measurableSet_singleton 0)
    have hEq : (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2) =
        T.indicator (fun _ ↦ (1 : ℝ)) := by
      ext q; simp only [G, T, Set.indicator, mem_ofPred_eq]
    rw [hEq]; exact measurable_const.indicator hTm
  have hGint : Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) :=
    integrable_lowerProb_kernel G hGm fun q ↦ by
      simp only [G, Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num
  have hshift_fin := ae_shift_stripExitTime_lt_top_of_cond hL hc hlam j₀ hfxm hfym
    MeasurableSet.univ fun u _ ↦ by
      have hy_eq : fy u = y := by rcases hj with rfl | rfl <;> simp [fy]
      rw [hy_eq]; exact hy
  have hae : (fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) z) =ᵐ[planarWalkProb]
      fun z ↦ G (z.1 0) (z.2 0) (planarWalkShift z) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam, hshift_fin] with z ⟨_, htend⟩ hfin
    have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
        planarOrthoPos 0 y c lam j₀ t z ∈ horizontalStrip L := by
      intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht]
      rcases hj with rfl | rfl <;> simpa using hy
    have hfin' : canonicalPlanarStripExitTime L c lam
        (0 + c * (planarOrthoDir j₀).1 * (planarInterarrivals lam z.1 0 : ℝ))
        (y + c * (planarOrthoDir j₀).2 * (planarInterarrivals lam z.1 0 : ℝ))
        (j₀ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
      simpa [fx, fy, planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le] using
        hfin trivial
    have hpos := (stripExit_untop_and_pos_of_stay htend hstay hfin').2
    simp only [S, G, fx, fy, Set.indicator, mem_ofPred_eq, hpos, planarInterarrivals_apply,
      NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
  rw [hind, integral_congr_ae hae, integral_planarWalkProb_split hGint]
  have hinner (u : ℝ≥0) :
      ((∫ z', G u true z' ∂planarWalkProb + ∫ z', G u false z' ∂planarWalkProb) / 2) =
        (planarStripLowerProb L c lam 1 0 y + planarStripLowerProb L c lam 3 0 y) / 2 := by
    have hy_eq : fy u = y := by rcases hj with rfl | rfl <;> simp [fy]
    have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb =
        planarStripLowerProb L c lam (j₀ + if b then 1 else 3) 0 y := by
      let Sb := {z' : PlanarWalkSpace |
        (planarStripExitPos L c lam (fx u) y (j₀ + if b then 1 else 3) z').2 = 0}
      have hSbm : MeasurableSet Sb :=
        (measurable_snd.comp (measurable_planarStripExitPos L c lam _ y _))
          (measurableSet_singleton 0)
      have hGeq : (fun z' ↦ G u b z') = Sb.indicator (fun _ ↦ (1 : ℝ)) := by
        ext z'; simp only [G, Sb, hy_eq, Set.indicator, mem_ofPred_eq]
      rw [hGeq, integral_indicator_const 1 hSbm, smul_eq_mul, mul_one,
        ← planarStripLowerProb_apply, planarStripLowerProb_independent_x L c lam _ _ 0 y]
    rw [hev true, hev false]
    rcases hj with rfl | rfl
    · norm_num
    · norm_num [add_comm]
  simp_rw [hinner]
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  rw [integral_const, probReal_univ, one_smul]

/-- Algebraic relation `p₀(x, y) = (p₁(x, y) + p₃(x, y)) / 2` (`\label{iside0}`). -/
theorem planarStripLowerProb_zero_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 0 x y =
      (planarStripLowerProb L c lam 1 x y + planarStripLowerProb L c lam 3 x y) / 2 := by
  rw [planarStripLowerProb_independent_x L c lam 0 x 0 y,
    planarStripLowerProb_independent_x L c lam 1 x 0 y,
    planarStripLowerProb_independent_x L c lam 3 x 0 y]
  exact planarStripLowerProb_horiz_eq hL hc hlam (Or.inl rfl) hy

/-- Algebraic relation `p₂(x, y) = (p₁(x, y) + p₃(x, y)) / 2` (`\label{iside0}`). -/
theorem planarStripLowerProb_two_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 2 x y =
      (planarStripLowerProb L c lam 1 x y + planarStripLowerProb L c lam 3 x y) / 2 := by
  rw [planarStripLowerProb_independent_x L c lam 2 x 0 y,
    planarStripLowerProb_independent_x L c lam 1 x 0 y,
    planarStripLowerProb_independent_x L c lam 3 x 0 y]
  exact planarStripLowerProb_horiz_eq hL hc hlam (Or.inr rfl) hy

private lemma planarStripLowerProb_one_eq_integral {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 1 0 y =
      ∫ w in y..L, ((lam / c) * Real.exp (-(lam / c) * (w - y))) *
        ((planarStripLowerProb L c lam 1 0 w + planarStripLowerProb L c lam 3 0 w) / 2) := by
  let T : ℝ := (L - y) / c
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr hy.2) hc.le
  let S := {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y 1 z).2 = 0}
  have hind : planarStripLowerProb L c lam 1 0 y =
      ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂planarWalkProb :=
    lowerProb_eq_integral_ind 1 y
  let fy : ℝ≥0 → ℝ := fun u ↦ y + c * ((u : ℝ) / lam)
  have hfym : Measurable fy := by fun_prop
  let G : ℝ≥0 → Bool → PlanarWalkSpace → ℝ := fun u b z' ↦
    if (u : ℝ) / lam ≤ T then
      {z : PlanarWalkSpace |
        (planarStripExitPos L c lam 0 (fy u) (1 + if b then 1 else 3) z).2 = 0}.indicator
        (fun _ ↦ (1 : ℝ)) z'
    else 0
  have hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2 := by
    let A : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) := {q | (q.1.1 : ℝ) / lam ≤ T}
    let Bset : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) :=
      {q | (planarStripExitPos L c lam 0 (fy q.1.1) (1 + if q.1.2 then 1 else 3) q.2).2 = 0}
    have hAm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
    have hBm : MeasurableSet Bset :=
      (measurable_snd.comp (measurable_planarStripExitPos_cond 1
        measurable_const (hfym.comp (measurable_fst.comp measurable_fst))))
        (measurableSet_singleton 0)
    have hEq : (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2) =
        A.indicator (Bset.indicator (fun _ ↦ (1 : ℝ))) := by
      ext q; simp only [G, A, Bset, Set.indicator, mem_ofPred_eq]
    rw [hEq]; exact (measurable_const.indicator hBm).indicator hAm
  have hGint := integrable_lowerProb_kernel G hGm fun q ↦ by
    simp only [G, Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num
  have hshift_fin := ae_shift_stripExitTime_lt_top_of_cond hL hc hlam 1
    (fx := fun _ ↦ (0 : ℝ)) measurable_const hfym
    (P := fun u : ℝ≥0 ↦ (u : ℝ) / lam ≤ T)
    (show MeasurableSet {u : ℝ≥0 | (u : ℝ) / lam ≤ T} from
      measurableSet_le (by fun_prop) measurable_const) fun u hu ↦ by
      dsimp only [fy]
      exact ⟨by have := hy.1; positivity, by linarith [(le_div_iff₀' hc).mp hu]⟩
  have hae : (fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) z) =ᵐ[planarWalkProb]
      fun z ↦ G (z.1 0) (z.2 0) (planarWalkShift z) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam, hshift_fin] with z ⟨_, htend⟩ hfin
    by_cases hu : ((z.1 0 : ℝ≥0) : ℝ) / lam ≤ T
    · have hs₀_eq : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
        simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
      have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
          planarOrthoPos 0 y c lam 1 t z ∈ horizontalStrip L := by
        intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht,
          planarOrthoDir_one]
        have ht_le : (t : ℝ) ≤ T := (NNReal.coe_le_coe.mpr ht).trans (hs₀_eq ▸ hu)
        dsimp only; simp only [mul_one]
        exact ⟨by have := hy.1; positivity, by linarith [(le_div_iff₀' hc).mp ht_le]⟩
      have hx_eq : 0 + c * (planarOrthoDir 1).1 * (planarInterarrivals lam z.1 0 : ℝ) = 0 := by
        simp [planarOrthoDir_one]
      have hy_eq : y + c * (planarOrthoDir 1).2 * (planarInterarrivals lam z.1 0 : ℝ) =
          fy (z.1 0) := by
        rw [hs₀_eq]; simp [fy, planarOrthoDir_one]
      have hfin' : canonicalPlanarStripExitTime L c lam
          (0 + c * (planarOrthoDir 1).1 * (planarInterarrivals lam z.1 0 : ℝ))
          (y + c * (planarOrthoDir 1).2 * (planarInterarrivals lam z.1 0 : ℝ))
          (1 + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
        rw [hx_eq, hy_eq]; exact hfin hu
      have hpos := (stripExit_untop_and_pos_of_stay htend hstay hfin').2
      simp only [S, G, hu, ↓reduceIte, Set.indicator, mem_ofPred_eq]
      rw [hpos, hx_eq, hy_eq]
    · push Not at hu
      have hhead : Real.toNNReal T < planarInterarrivals lam z.1 0 := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT, planarInterarrivals_apply,
          NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
        exact hu
      have hpos := (stripExitPos_eq_of_direct_up (x := 0) hc hy.1 hy.2 hhead).2
      simp [S, G, not_le.mpr hu, hpos, hL.ne']
  rw [hind, integral_congr_ae hae, integral_planarWalkProb_split hGint]
  have hinner (u : ℝ≥0) :
      ((∫ z', G u true z' ∂planarWalkProb + ∫ z', G u false z' ∂planarWalkProb) / 2) =
        (Set.Iic T).indicator
          (fun s ↦ (planarStripLowerProb L c lam 1 0 (y + c * s) +
            planarStripLowerProb L c lam 3 0 (y + c * s)) / 2) ((u : ℝ) / lam) := by
    by_cases hu : (u : ℝ) / lam ≤ T
    · have hyu : y + c * ((u : ℝ) / lam) ∈ Set.Icc 0 L :=
        ⟨by have := hy.1; positivity, by linarith [(le_div_iff₀' hc).mp hu]⟩
      have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb =
          planarStripLowerProb L c lam (1 + if b then 1 else 3) 0 (y + c * ((u : ℝ) / lam)) := by
        let Sb := {z' : PlanarWalkSpace |
          (planarStripExitPos L c lam 0 (fy u) (1 + if b then 1 else 3) z').2 = 0}
        have hSbm : MeasurableSet Sb :=
          (measurable_snd.comp (measurable_planarStripExitPos L c lam 0 _ _))
            (measurableSet_singleton 0)
        have hGeq : (fun z' ↦ G u b z') = Sb.indicator (fun _ ↦ (1 : ℝ)) := by
          ext z'; simp only [G, Sb, hu, ↓reduceIte, Set.indicator, mem_ofPred_eq]
        rw [hGeq, integral_indicator_const 1 hSbm, smul_eq_mul, mul_one,
          ← planarStripLowerProb_apply]
      rw [hev true, hev false, Set.indicator_of_mem hu]
      have h0 := planarStripLowerProb_zero_eq hL hc hlam 0 hyu
      have h2 := planarStripLowerProb_two_eq hL hc hlam 0 hyu
      have h13 : (1 : Fin 4) + (if true then 1 else 3) = 2 := by decide
      have h10 : (1 : Fin 4) + (if false then 1 else 3) = 0 := by decide
      rw [h13, h10, h2, h0]; ring
    · simp [G, hu]
  simp_rw [hinner]
  rw [integral_nnrealExp_div_Iic_eq hlam hT]
  dsimp only [T]
  exact integral_exp_shift_up hc (fun w ↦
    (planarStripLowerProb L c lam 1 0 w + planarStripLowerProb L c lam 3 0 w) / 2)

private lemma planarStripLowerProb_three_eq_integral {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 3 0 y =
      1 * Real.exp (-(lam / c) * y) +
        ∫ w in (0 : ℝ)..y, ((lam / c) * Real.exp (-(lam / c) * (y - w))) *
          ((planarStripLowerProb L c lam 1 0 w + planarStripLowerProb L c lam 3 0 w) / 2) := by
  let T : ℝ := y / c
  have hT : 0 ≤ T := div_nonneg hy.1 hc.le
  let S := {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y 3 z).2 = 0}
  have hind : planarStripLowerProb L c lam 3 0 y =
      ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z ∂planarWalkProb :=
    lowerProb_eq_integral_ind 3 y
  let fy : ℝ≥0 → ℝ := fun u ↦ y - c * ((u : ℝ) / lam)
  have hfym : Measurable fy := by fun_prop
  let G : ℝ≥0 → Bool → PlanarWalkSpace → ℝ := fun u b z' ↦
    if (u : ℝ) / lam ≤ T then
      {z : PlanarWalkSpace |
        (planarStripExitPos L c lam 0 (fy u) (3 + if b then 1 else 3) z).2 = 0}.indicator
        (fun _ ↦ (1 : ℝ)) z'
    else 1
  have hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2 := by
    let A : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) := {q | (q.1.1 : ℝ) / lam ≤ T}
    let Bset : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) :=
      {q | (planarStripExitPos L c lam 0 (fy q.1.1) (3 + if q.1.2 then 1 else 3) q.2).2 = 0}
    have hAm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
    have hBm : MeasurableSet Bset :=
      (measurable_snd.comp (measurable_planarStripExitPos_cond 3
        measurable_const (hfym.comp (measurable_fst.comp measurable_fst))))
        (measurableSet_singleton 0)
    have hEq : (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2) =
        fun q ↦ if q ∈ A then Bset.indicator (fun _ ↦ (1 : ℝ)) q else 1 := by
      ext q; simp only [G, A, Bset, Set.indicator, mem_ofPred_eq]
    rw [hEq]; exact Measurable.ite hAm (measurable_const.indicator hBm) measurable_const
  have hGint := integrable_lowerProb_kernel G hGm fun q ↦ by
    simp only [G, Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num
  have hshift_fin := ae_shift_stripExitTime_lt_top_of_cond hL hc hlam 3
    (fx := fun _ ↦ (0 : ℝ)) measurable_const hfym
    (P := fun u : ℝ≥0 ↦ (u : ℝ) / lam ≤ T)
    (show MeasurableSet {u : ℝ≥0 | (u : ℝ) / lam ≤ T} from
      measurableSet_le (by fun_prop) measurable_const) fun u hu ↦ by
      dsimp only [fy]
      have : 0 ≤ c * ((u : ℝ) / lam) := by positivity
      exact ⟨by linarith [(le_div_iff₀' hc).mp hu], by linarith [hy.2]⟩
  have hae : (fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) z) =ᵐ[planarWalkProb]
      fun z ↦ G (z.1 0) (z.2 0) (planarWalkShift z) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam, hshift_fin] with
      z ⟨hpos, htend⟩ hfin
    by_cases hu : ((z.1 0 : ℝ≥0) : ℝ) / lam ≤ T
    · have hs₀_eq : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
        simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
      have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
          planarOrthoPos 0 y c lam 3 t z ∈ horizontalStrip L := by
        intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht,
          planarOrthoDir_three]
        have ht_le : (t : ℝ) ≤ T := (NNReal.coe_le_coe.mpr ht).trans (hs₀_eq ▸ hu)
        dsimp only; simp only [mul_neg, mul_one]
        exact ⟨by linarith [(le_div_iff₀' hc).mp ht_le],
          by have := hy.2; linarith [mul_nonneg hc.le (NNReal.coe_nonneg t)]⟩
      have hx_eq : 0 + c * (planarOrthoDir 3).1 * (planarInterarrivals lam z.1 0 : ℝ) = 0 := by
        simp [planarOrthoDir_three]
      have hy_eq : y + c * (planarOrthoDir 3).2 * (planarInterarrivals lam z.1 0 : ℝ) =
          fy (z.1 0) := by
        rw [hs₀_eq]; simp [fy, planarOrthoDir_three]; ring
      have hfin' : canonicalPlanarStripExitTime L c lam
          (0 + c * (planarOrthoDir 3).1 * (planarInterarrivals lam z.1 0 : ℝ))
          (y + c * (planarOrthoDir 3).2 * (planarInterarrivals lam z.1 0 : ℝ))
          (3 + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
        rw [hx_eq, hy_eq]; exact hfin hu
      have hpos' := (stripExit_untop_and_pos_of_stay htend hstay hfin').2
      simp only [S, G, hu, ↓reduceIte, Set.indicator, mem_ofPred_eq]
      rw [hpos', hx_eq, hy_eq]
    · push Not at hu
      rcases hy.1.eq_or_lt with rfl | hy0_pos
      · have hpos' := (stripExitPos_eq_of_direct_down_zero (L := L) (x := 0) hc (hpos 0)).2
        simp [S, G, not_le.mpr hu, hpos']
      · have hhead : Real.toNNReal T < planarInterarrivals lam z.1 0 := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT, planarInterarrivals_apply,
            NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
          exact hu
        have hpos' := (stripExitPos_eq_of_direct_down (x := 0) hc hy0_pos hy.2 hhead).2
        simp [S, G, not_le.mpr hu, hpos']
  rw [hind, integral_congr_ae hae, integral_planarWalkProb_split hGint]
  have hsplit_fn : ∀ u : ℝ≥0,
      ((∫ z', G u true z' ∂planarWalkProb + ∫ z', G u false z' ∂planarWalkProb) / 2) =
      (if T < (u : ℝ) / lam then (1 : ℝ) else 0) +
        (Set.Iic T).indicator
          (fun s ↦ (planarStripLowerProb L c lam 1 0 (y - c * s) +
            planarStripLowerProb L c lam 3 0 (y - c * s)) / 2) ((u : ℝ) / lam) := by
    intro u
    have : IsProbabilityMeasure planarWalkProb := inferInstance
    by_cases hu : (u : ℝ) / lam ≤ T
    · have hyu : y - c * ((u : ℝ) / lam) ∈ Set.Icc 0 L := by
        have : 0 ≤ c * ((u : ℝ) / lam) := by positivity
        exact ⟨by linarith [(le_div_iff₀' hc).mp hu], by linarith [hy.2]⟩
      have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb =
          planarStripLowerProb L c lam (3 + if b then 1 else 3) 0 (y - c * ((u : ℝ) / lam)) := by
        let Sb := {z' : PlanarWalkSpace |
          (planarStripExitPos L c lam 0 (fy u) (3 + if b then 1 else 3) z').2 = 0}
        have hSbm : MeasurableSet Sb :=
          (measurable_snd.comp (measurable_planarStripExitPos L c lam 0 _ _))
            (measurableSet_singleton 0)
        have hGeq : (fun z' ↦ G u b z') = Sb.indicator (fun _ ↦ (1 : ℝ)) := by
          ext z'; simp only [G, Sb, hu, ↓reduceIte, Set.indicator, mem_ofPred_eq]
        rw [hGeq, integral_indicator_const 1 hSbm, smul_eq_mul, mul_one,
          ← planarStripLowerProb_apply]
      simp only [not_lt.mpr hu, ↓reduceIte, zero_add,
        Set.indicator_of_mem (show (u : ℝ) / lam ∈ Set.Iic T from hu)]
      rw [hev true, hev false]
      have h0 := planarStripLowerProb_zero_eq hL hc hlam 0 hyu
      have h2 := planarStripLowerProb_two_eq hL hc hlam 0 hyu
      have h30 : (3 : Fin 4) + (if true then 1 else 3) = 0 := by decide
      have h32 : (3 : Fin 4) + (if false then 1 else 3) = 2 := by decide
      rw [h30, h32, h0, h2]; ring
    · push Not at hu
      simp [G, not_le.mpr hu, hu]
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hint_tail : Integrable (fun u : ℝ≥0 ↦ if T < (u : ℝ) / lam then (1 : ℝ) else 0)
      (TauCeti.Probability.nnrealExpMeasure 1) := by
    refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]; split_ifs <;> norm_num
  have hint_main : Integrable (fun u : ℝ≥0 ↦ (Set.Iic T).indicator
      (fun s ↦ (planarStripLowerProb L c lam 1 0 (y - c * s) +
        planarStripLowerProb L c lam 3 0 (y - c * s)) / 2) ((u : ℝ) / lam))
      (TauCeti.Probability.nnrealExpMeasure 1) := by
    have hm_s : Measurable fun s : ℝ ↦
        (planarStripLowerProb L c lam 1 0 (y - c * s) +
          planarStripLowerProb L c lam 3 0 (y - c * s)) / 2 :=
      (((measurable_planarStripLowerProb_y L c lam 1 0).comp (by fun_prop)).add
        ((measurable_planarStripLowerProb_y L c lam 3 0).comp (by fun_prop))).div_const 2
    refine Integrable.of_bound
      ((hm_s.indicator measurableSet_Iic).comp (by fun_prop)).aestronglyMeasurable
      1 (Eventually.of_forall fun u ↦ ?_)
    by_cases hm : (u : ℝ) / lam ∈ Set.Iic T
    · rw [Set.indicator_of_mem hm, Real.norm_eq_abs, abs_of_nonneg (by
        linarith [planarStripLowerProb_nonneg L c lam 1 0 (y - c * ((u : ℝ) / lam)),
          planarStripLowerProb_nonneg L c lam 3 0 (y - c * ((u : ℝ) / lam))])]
      linarith [planarStripLowerProb_le_one L c lam 1 0 (y - c * ((u : ℝ) / lam)),
        planarStripLowerProb_le_one L c lam 3 0 (y - c * ((u : ℝ) / lam))]
    · simp [Set.indicator_of_notMem hm]
  rw [integral_congr_ae (Eventually.of_forall hsplit_fn), integral_add hint_tail hint_main]
  have htail_eq : ∫ u : ℝ≥0, (if T < (u : ℝ) / lam then (1 : ℝ) else 0)
      ∂TauCeti.Probability.nnrealExpMeasure 1 = 1 * Real.exp (-(lam / c) * y) := by
    have hms : MeasurableSet {u : ℝ≥0 | T < (u : ℝ) / lam} :=
      measurableSet_Ioi.preimage (by fun_prop : Measurable fun u : ℝ≥0 ↦ (u : ℝ) / lam)
    have hind_t : (fun u : ℝ≥0 ↦ if T < (u : ℝ) / lam then (1 : ℝ) else 0) =
        {u : ℝ≥0 | T < (u : ℝ) / lam}.indicator (fun _ ↦ (1 : ℝ)) := by ext u; simp [Set.indicator]
    rw [hind_t, integral_indicator_const (1 : ℝ) hms, smul_eq_mul, mul_one,
      probReal_nnrealExp_div_gt hlam hT]
    dsimp only [T]
    rw [one_mul, show -(lam * (y / c)) = -(lam / c) * y by ring]
  rw [htail_eq, integral_nnrealExp_div_Iic_eq hlam hT]
  dsimp only [T]; congr 1
  exact integral_exp_shift_down hc (fun w ↦
    (planarStripLowerProb L c lam 1 0 w + planarStripLowerProb L c lam 3 0 w) / 2)

private lemma planarStripLowerProb_volterra_continuous {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) :
    ContinuousOn (fun v ↦ planarStripLowerProb L c lam 1 0 v) (Set.Icc 0 L) ∧
      ContinuousOn (fun v ↦ planarStripLowerProb L c lam 3 0 v) (Set.Icc 0 L) :=
  continuousOn_coupled_volterra_system
    (L := L) (k := lam / c) (a := 1) (b := 0) (B := 1)
    (measurable_planarStripLowerProb_y L c lam 1 0)
    (measurable_planarStripLowerProb_y L c lam 3 0)
    (fun v _ ↦ by rw [abs_of_nonneg (planarStripLowerProb_nonneg _ _ _ _ _ _)]
                  exact planarStripLowerProb_le_one _ _ _ _ _ _)
    (fun v _ ↦ by rw [abs_of_nonneg (planarStripLowerProb_nonneg _ _ _ _ _ _)]
                  exact planarStripLowerProb_le_one _ _ _ _ _ _)
    (fun v hv ↦ by simpa using planarStripLowerProb_one_eq_integral hL hc hlam hv)
    (fun v hv ↦ by simpa using planarStripLowerProb_three_eq_integral hL hc hlam hv)

private lemma planarStripLowerProb_volterra_deriv {L c lam y : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripLowerProb L c lam 1 0 y')
        ((lam / c) * (planarStripLowerProb L c lam 1 0 y -
          planarStripLowerProb L c lam 3 0 y) / 2 - (lam / c) * 0) y ∧
      HasDerivAt (fun y' : ℝ ↦ planarStripLowerProb L c lam 3 0 y')
        ((lam / c) * (planarStripLowerProb L c lam 1 0 y -
          planarStripLowerProb L c lam 3 0 y) / 2 + (lam / c) * 0) y :=
  hasDerivAt_coupled_volterra_system (L := L) (k := lam / c) (a := 1) (b := 0) (B := 1)
    hy (measurable_planarStripLowerProb_y L c lam 1 0)
    (measurable_planarStripLowerProb_y L c lam 3 0)
    (fun v _ ↦ by rw [abs_of_nonneg (planarStripLowerProb_nonneg _ _ _ _ _ _)]
                  exact planarStripLowerProb_le_one _ _ _ _ _ _)
    (fun v _ ↦ by rw [abs_of_nonneg (planarStripLowerProb_nonneg _ _ _ _ _ _)]
                  exact planarStripLowerProb_le_one _ _ _ _ _ _)
    (fun v hv ↦ by simpa using planarStripLowerProb_one_eq_integral hL hc hlam hv)
    (fun v hv ↦ by simpa using planarStripLowerProb_three_eq_integral hL hc hlam hv)

/-- First equation of the reduced ODE system (`\label{reducedbivpdsys}`, L637) for the
lower-boundary exit probability: `∂_y p₁(x, y) = (λ / (2 c)) * (p₁(x, y) - p₃(x, y))`. -/
theorem hasDerivAt_planarStripLowerProb_one {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripLowerProb L c lam 1 x y')
      ((lam / (2 * c)) * (planarStripLowerProb L c lam 1 x y -
        planarStripLowerProb L c lam 3 x y)) y := by
  have hfun (j₀ : Fin 4) : (fun y' : ℝ ↦ planarStripLowerProb L c lam j₀ x y') =
      fun y' : ℝ ↦ planarStripLowerProb L c lam j₀ 0 y' :=
    funext fun y' ↦ planarStripLowerProb_independent_x L c lam j₀ x 0 y'
  rw [hfun 1, planarStripLowerProb_independent_x L c lam 1 x 0 y,
    planarStripLowerProb_independent_x L c lam 3 x 0 y]
  refine (planarStripLowerProb_volterra_deriv hL hc hlam hy).1.congr_deriv ?_; ring

/-- Second equation of the reduced ODE system (`\label{reducedbivpdsys}`, L638) for the
lower-boundary exit probability: `∂_y p₃(x, y) = (λ / (2 c)) * (p₁(x, y) - p₃(x, y))`. -/
theorem hasDerivAt_planarStripLowerProb_three {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripLowerProb L c lam 3 x y')
      ((lam / (2 * c)) * (planarStripLowerProb L c lam 1 x y -
        planarStripLowerProb L c lam 3 x y)) y := by
  have hfun (j₀ : Fin 4) : (fun y' : ℝ ↦ planarStripLowerProb L c lam j₀ x y') =
      fun y' : ℝ ↦ planarStripLowerProb L c lam j₀ 0 y' :=
    funext fun y' ↦ planarStripLowerProb_independent_x L c lam j₀ x 0 y'
  rw [hfun 3, planarStripLowerProb_independent_x L c lam 1 x 0 y,
    planarStripLowerProb_independent_x L c lam 3 x 0 y]
  refine (planarStripLowerProb_volterra_deriv hL hc hlam hy).2.congr_deriv ?_; ring

private lemma planarStripLowerProb_one_and_three {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 1 x y = lam * (L - y) / (lam * L + 2 * c) ∧
      planarStripLowerProb L c lam 3 x y = (2 * c + lam * (L - y)) / (lam * L + 2 * c) := by
  have hden : lam * L + 2 * c ≠ 0 := by positivity
  let f₁ : ℝ → ℝ := fun y' ↦ planarStripLowerProb L c lam 1 x y'
  let f₃ : ℝ → ℝ := fun y' ↦ planarStripLowerProb L c lam 3 x y'
  let g₁ : ℝ → ℝ := fun y' ↦ lam * (L - y') / (lam * L + 2 * c)
  let g₃ : ℝ → ℝ := fun y' ↦ (2 * c + lam * (L - y')) / (lam * L + 2 * c)
  obtain ⟨hf₁c0, hf₃c0⟩ := planarStripLowerProb_volterra_continuous hL hc hlam
  have hf₁c : ContinuousOn f₁ (Set.Icc 0 L) :=
    hf₁c0.congr fun v _ ↦ planarStripLowerProb_independent_x L c lam 1 x 0 v
  have hf₃c : ContinuousOn f₃ (Set.Icc 0 L) :=
    hf₃c0.congr fun v _ ↦ planarStripLowerProb_independent_x L c lam 3 x 0 v
  have hg₁c : ContinuousOn g₁ (Set.Icc 0 L) := by fun_prop
  have hg₃c : ContinuousOn g₃ (Set.Icc 0 L) := by fun_prop
  have hdg₁ (u : ℝ) (_ : u ∈ Set.Ioo 0 L) :
      HasDerivAt g₁ ((lam / (2 * c)) * (g₁ u - g₃ u) - 0) u := by
    have hd : HasDerivAt g₁ (-(lam / (lam * L + 2 * c))) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ lam * (L - t)) (-lam) u := by
        simpa using ((hasDerivAt_const u L).sub (hasDerivAt_id u)).const_mul lam
      convert hlin.div_const (lam * L + 2 * c) using 1; ring
    refine hd.congr_deriv ?_; dsimp only [g₁, g₃]; field_simp [hc.ne', hden]; ring
  have hdg₃ (u : ℝ) (_ : u ∈ Set.Ioo 0 L) :
      HasDerivAt g₃ ((lam / (2 * c)) * (g₁ u - g₃ u) + 0) u := by
    have hd : HasDerivAt g₃ (-(lam / (lam * L + 2 * c))) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * c + lam * (L - t)) (-lam) u :=
        ((hasDerivAt_const u (2 * c)).add
          (((hasDerivAt_const u L).sub (hasDerivAt_id u)).const_mul lam)).congr_deriv (by ring)
      convert hlin.div_const (lam * L + 2 * c) using 1; ring
    refine hd.congr_deriv ?_; dsimp only [g₁, g₃]; field_simp [hc.ne', hden]; ring
  exact eqOn_Icc_of_coupled_ode_bvp hL (by positivity) hf₁c hf₃c hg₁c hg₃c
    (by dsimp only [f₁, g₁]; rw [planarStripLowerProb_one_upper hL hc hlam x]; simp)
    (by dsimp only [f₃, g₃]; rw [planarStripLowerProb_three_lower hc hlam x]; simp only [sub_zero]
        field_simp [hden]; ring)
    (fun u hu ↦ by simpa using hasDerivAt_planarStripLowerProb_one hL hc hlam x hu)
    hdg₁
    (fun u hu ↦ by simpa using hasDerivAt_planarStripLowerProb_three hL hc hlam x hu)
    hdg₃ y hy

/-- Exact conditional lower-boundary exit probability `p₁(x, y) = λ (L - y) / (λ L + 2 c)` for
initial upward direction `d₁` (`Theorem 6`, `\label{thm:p}`, `\label{iside1}`). -/
theorem planarStripLowerProb_one {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 1 x y = lam * (L - y) / (lam * L + 2 * c) :=
  (planarStripLowerProb_one_and_three hL hc hlam x hy).1

/-- Exact conditional lower-boundary exit probability `p₃(x, y) = (2 c + λ (L - y)) / (λ L + 2 c)`
for initial downward direction `d₃` (`Theorem 6`, `\label{thm:p}`, `\label{iside1}`). -/
theorem planarStripLowerProb_three {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 3 x y = (2 * c + lam * (L - y)) / (lam * L + 2 * c) :=
  (planarStripLowerProb_one_and_three hL hc hlam x hy).2

/-- Exact conditional lower-boundary exit probability `p₀(x, y) = (c + λ (L - y)) / (λ L + 2 c)`
for initial rightward direction `d₀` (`Theorem 6`, `\label{thm:p}`, `\label{iside2}`). -/
theorem planarStripLowerProb_zero {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 0 x y = (c + lam * (L - y)) / (lam * L + 2 * c) := by
  have hden : lam * L + 2 * c ≠ 0 := by positivity
  rw [planarStripLowerProb_zero_eq hL hc hlam x hy,
    planarStripLowerProb_one hL hc hlam x hy, planarStripLowerProb_three hL hc hlam x hy]
  field_simp [hden]; ring

/-- Exact conditional lower-boundary exit probability `p₂(x, y) = (c + λ (L - y)) / (λ L + 2 c)`
for initial leftward direction `d₂` (`Theorem 6`, `\label{thm:p}`, `\label{iside2}`). -/
theorem planarStripLowerProb_two {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProb L c lam 2 x y = (c + lam * (L - y)) / (lam * L + 2 * c) := by
  have hden : lam * L + 2 * c ≠ 0 := by positivity
  rw [planarStripLowerProb_two_eq hL hc hlam x hy,
    planarStripLowerProb_one hL hc hlam x hy, planarStripLowerProb_three hL hc hlam x hy]
  field_simp [hden]; ring

/-- Exact unconditional lower-boundary exit probability `p(x, y) = (c + λ (L - y)) / (λ L + 2 c)`
from `horizontalStrip L` (`Theorem 6`, `\label{thm:p}`, `\label{iside2}`, `\label{introdu:p}`). -/
theorem planarStripLowerProbUncond_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerProbUncond L c lam x y = (c + lam * (L - y)) / (lam * L + 2 * c) := by
  have hden : lam * L + 2 * c ≠ 0 := by positivity
  rw [planarStripLowerProbUncond_apply, planarStripLowerProb_zero hL hc hlam x hy,
    planarStripLowerProb_one hL hc hlam x hy, planarStripLowerProb_two hL hc hlam x hy,
    planarStripLowerProb_three hL hc hlam x hy]
  field_simp [hden]; ring

/-- Closed-form lower-boundary exit probability for any `IsPlanarOrthogonalProcess` starting in
direction `d₁` (`Theorem 6`, `\label{iside1}`). -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 1 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    P.real {ω | Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0) ω = 0} = lam * (L - y) / (lam * L + 2 * c) :=
  (h.probReal_strip_lower_eq L).trans (planarStripLowerProb_one hL h.2.1 h.2.2.1 x hy)

/-- Closed-form lower-boundary exit probability for any `IsPlanarOrthogonalProcess` starting in
direction `d₃` (`Theorem 6`, `\label{iside1}`). -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_eq_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 3 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    P.real {ω | Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0) ω = 0} = (2 * c + lam * (L - y)) / (lam * L + 2 * c) :=
  (h.probReal_strip_lower_eq L).trans (planarStripLowerProb_three hL h.2.1 h.2.2.1 x hy)

/-- Closed-form lower-boundary exit probability for any `IsPlanarOrthogonalProcess` starting in
direction `d₀` (`Theorem 6`, `\label{iside2}`). -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 0 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    P.real {ω | Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0) ω = 0} = (c + lam * (L - y)) / (lam * L + 2 * c) :=
  (h.probReal_strip_lower_eq L).trans (planarStripLowerProb_zero hL h.2.1 h.2.2.1 x hy)

/-- Closed-form lower-boundary exit probability for any `IsPlanarOrthogonalProcess` starting in
direction `d₂` (`Theorem 6`, `\label{iside2}`). -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_eq_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 2 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    P.real {ω | Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0) ω = 0} = (c + lam * (L - y)) / (lam * L + 2 * c) :=
  (h.probReal_strip_lower_eq L).trans (planarStripLowerProb_two hL h.2.1 h.2.2.1 x hy)

/-- Closed-form unconditional lower-boundary exit probability under `uncondPlanarProb`
(`Theorem 6`, `\label{iside2}`, `\label{introdu:p}`). -/
theorem probReal_uncondPlanar_strip_lower_eq_closed {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    uncondPlanarProb.real {q | (canonicalUncondPlanarPos x y c lam
      ((canonicalUncondPlanarStripExitTime L c lam x y q).untopD 0) q).2 = 0} =
      (c + lam * (L - y)) / (lam * L + 2 * c) :=
  (probReal_uncondPlanar_strip_lower_eq L c lam x y).trans
    (planarStripLowerProbUncond_eq hL hc hlam x hy)

end PlanarStripLowerProbTheorems

end Papers.arxiv_2605_05430

end
