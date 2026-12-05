module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyin Wang, "Primitive inhomogeneous
   approximation for fixed non-singular frequencies", arXiv:2606.04371,
   https://arxiv.org/abs/2606.04371. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04371.Basic

import PaperLib.NumberTheory.DiophantineApproximation.Metric.LinearForm
import PaperLib.Probability.BorelCantelli.FatouSet
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Full Lebesgue Measure of Non-Singular Frequencies

This module formalizes Appendix A of Xueyin Wang's paper *"Primitive inhomogeneous approximation
for fixed non-singular frequencies"* (`arXiv:2606.04371`, `arXiv math.DS (2026)`), proving that
the set `NonSingularFreq d` ($\Lambda^d \subseteq \mathbb{R}^d$) of non-singular simultaneous
frequencies has full Lebesgue measure for every dimension `1 ≤ d` (and in particular for `2 ≤ d`).

## Main declarations

- **Torus approximation profile and singular locus**: `torusPsi`, `badTorusApprox`,
  `badTorusSet`, `singularTorusSet`, `singularTorusSet_eq_limsup_zero`.
- **Measure preservation of integer multiplication**: `measurePreserving_nsmul_unitAddCircle`,
  `measurePreserving_nsmul_unitAddTorus`, `volume_badTorusApprox_le`.
- **Nullity of singular frequencies**: `volume_badTorusSet_le`, `volume_singularTorusSet_eq_zero`,
  `measurePreserving_torusMk_restrict_Ioc`, `ae_exists_isGoodScaleSequence`.
- **Full measure of non-singular frequencies**: `ae_linearIndependent_cons_one`,
  `ae_mem_nonSingularFreq`, `volume_compl_nonSingularFreq_eq_zero`, `nonSingularFreq_zero`.

## Source correspondence

- Appendix A (Full measure of non-singular set): `ae_mem_nonSingularFreq` and
  `volume_compl_nonSingularFreq_eq_zero`. Note that `1 ≤ d` is required since for `d = 0`,
  `Fin 0 → ℝ` is a singleton where `torusInfNorm` vanishes identically (`nonSingularFreq_zero`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_04371

open MeasureTheory
open scoped ENNReal

/-! ### Torus minimum approximation profile and singular locus -/

section TorusSingularLocus

/-- Minimum torus norm `ψ_x(N) = min_{1 ≤ q ≤ N} ‖q • x‖` for `1 ≤ N` (and `0` for `N = 0`). -/
def torusPsi {d : ℕ} (x : UnitAddTorus (Fin d)) (N : ℕ) : ℝ :=
  if hN : 1 ≤ N then
    (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) fun q ↦ ‖q • x‖
  else 0

/-- Unfolding lemma for `torusPsi`. -/
lemma torusPsi_def {d : ℕ} (x : UnitAddTorus (Fin d)) (N : ℕ) :
    torusPsi x N =
      if hN : 1 ≤ N then
        (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) fun q ↦ ‖q • x‖
      else 0 :=
  rfl

/-- Evaluation of `torusPsi` when `1 ≤ N`. -/
lemma torusPsi_of_one_le {d : ℕ} (x : UnitAddTorus (Fin d)) {N : ℕ} (hN : 1 ≤ N) :
    torusPsi x N =
      (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) fun q ↦ ‖q • x‖ :=
  dite_eq_left hN

/-- `torusPsi x N` is always nonnegative. -/
lemma torusPsi_nonneg {d : ℕ} (x : UnitAddTorus (Fin d)) (N : ℕ) : 0 ≤ torusPsi x N := by
  by_cases hN : 1 ≤ N
  · rw [torusPsi_of_one_le x hN]
    exact Finset.le_inf' _ _ fun q _ ↦ norm_nonneg _
  · simp [torusPsi_def, hN]

/-- `torusPsi x N` is bounded above by `‖q • x‖` for any `1 ≤ q ≤ N`. -/
lemma torusPsi_le_norm_nsmul {d : ℕ} (x : UnitAddTorus (Fin d)) {q N : ℕ}
    (hq1 : 1 ≤ q) (hqN : q ≤ N) : torusPsi x N ≤ ‖q • x‖ := by
  have hN : 1 ≤ N := hq1.trans hqN
  rw [torusPsi_of_one_le x hN]
  exact Finset.inf'_le (fun m ↦ ‖m • x‖) (Finset.mem_Icc.mpr ⟨hq1, hqN⟩)

/-- Characterization of `torusPsi x N < r` for `1 ≤ N`. -/
lemma torusPsi_lt_iff {d : ℕ} {x : UnitAddTorus (Fin d)} {N : ℕ} (hN : 1 ≤ N) {r : ℝ} :
    torusPsi x N < r ↔ ∃ q ∈ Finset.Icc 1 N, ‖q • x‖ < r := by
  simp only [torusPsi_of_one_le x hN, Finset.inf'_lt_iff]

/-- Characterization of `r ≤ torusPsi x N` for `1 ≤ N`. -/
lemma le_torusPsi_iff {d : ℕ} {x : UnitAddTorus (Fin d)} {N : ℕ} (hN : 1 ≤ N) {r : ℝ} :
    r ≤ torusPsi x N ↔ ∀ q ∈ Finset.Icc 1 N, r ≤ ‖q • x‖ := by
  simp only [torusPsi_of_one_le x hN, Finset.le_inf'_iff]

/-- The finite union `A_N(ε)` of torus points `x` satisfying `‖q • x‖ < ε * N ^ (-1 / d)` for
some `1 ≤ q ≤ N`. -/
def badTorusApprox (d : ℕ) (ε : ℝ) (N : ℕ) : Set (UnitAddTorus (Fin d)) :=
  ⋃ q ∈ Finset.Icc 1 N, {x | ‖q • x‖ < ε * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))}

/-- Unfolding lemma for `badTorusApprox`. -/
lemma badTorusApprox_def (d : ℕ) (ε : ℝ) (N : ℕ) :
    badTorusApprox d ε N =
      ⋃ q ∈ Finset.Icc 1 N, {x | ‖q • x‖ < ε * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))} :=
  rfl

/-- Membership characterization for `badTorusApprox`. -/
@[simp, grind =]
lemma mem_badTorusApprox_iff {d : ℕ} {ε : ℝ} {N : ℕ} {x : UnitAddTorus (Fin d)} :
    x ∈ badTorusApprox d ε N ↔
      ∃ q ∈ Finset.Icc 1 N, ‖q • x‖ < ε * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  simp [badTorusApprox_def]

/-- For `1 ≤ N`, `x ∈ badTorusApprox d ε N` iff `torusPsi x N < ε * N ^ (-1 / d)`. -/
lemma mem_badTorusApprox_iff_torusPsi_lt {d : ℕ} {ε : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {x : UnitAddTorus (Fin d)} :
    x ∈ badTorusApprox d ε N ↔ torusPsi x N < ε * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  rw [mem_badTorusApprox_iff, torusPsi_lt_iff hN]

/-- The set `S(ε)` of torus points `x` satisfying `ψ_x(N) < ε * N ^ (-1 / d)` for all
sufficiently large `N`. -/
def badTorusSet (d : ℕ) (ε : ℝ) : Set (UnitAddTorus (Fin d)) :=
  {x | ∀ᶠ N in Filter.atTop, torusPsi x N < ε * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))}

/-- Unfolding lemma for `badTorusSet`. -/
lemma badTorusSet_def (d : ℕ) (ε : ℝ) :
    badTorusSet d ε =
      {x | ∀ᶠ N in Filter.atTop, torusPsi x N < ε * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))} :=
  rfl

/-- Membership characterization for `badTorusSet`. -/
@[simp, grind =]
lemma mem_badTorusSet_iff {d : ℕ} {ε : ℝ} {x : UnitAddTorus (Fin d)} :
    x ∈ badTorusSet d ε ↔
      ∀ᶠ N in Filter.atTop, torusPsi x N < ε * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
  Iff.rfl

/-- Every point of `badTorusSet d ε` belongs to `Filter.liminf (badTorusApprox d ε) Filter.atTop`.
-/
lemma badTorusSet_subset_liminf_badTorusApprox (d : ℕ) (ε : ℝ) :
    badTorusSet d ε ⊆ Filter.liminf (badTorusApprox d ε) Filter.atTop := by
  intro x hx
  rw [Filter.mem_liminf_iff_eventually_mem]
  filter_upwards [mem_badTorusSet_iff.mp hx, Filter.eventually_ge_atTop 1] with N hlt hN
  exact (mem_badTorusApprox_iff_torusPsi_lt hN).mpr hlt

/-- The singular torus locus `Σ = ⋂ k : ℕ, S(1 / (k + 1))` on `UnitAddTorus (Fin d)`. -/
def singularTorusSet (d : ℕ) : Set (UnitAddTorus (Fin d)) :=
  ⋂ k : ℕ, badTorusSet d (1 / ((k : ℝ) + 1))

/-- Unfolding lemma for `singularTorusSet`. -/
lemma singularTorusSet_def (d : ℕ) :
    singularTorusSet d = ⋂ k : ℕ, badTorusSet d (1 / ((k : ℝ) + 1)) :=
  rfl

/-- Membership characterization for `singularTorusSet`. -/
@[simp, grind =]
lemma mem_singularTorusSet_iff {d : ℕ} {x : UnitAddTorus (Fin d)} :
    x ∈ singularTorusSet d ↔ ∀ k : ℕ, x ∈ badTorusSet d (1 / ((k : ℝ) + 1)) :=
  Set.mem_iInter

/-- Characterization of `singularTorusSet d` as the locus where
`limsup_{N → ∞} N ^ (1 / d) * ψ_x(N) = 0` in `ℝ≥0∞`. -/
theorem singularTorusSet_eq_limsup_zero (d : ℕ) :
    singularTorusSet d =
      {x : UnitAddTorus (Fin d) |
        Filter.limsup
          (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * torusPsi x N))
          Filter.atTop = 0} := by
  ext x
  have hmul_inv : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) = 1 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [← Real.rpow_add hNpos, show (1 : ℝ) / (d : ℝ) + -(1 : ℝ) / (d : ℝ) = 0 by ring,
      Real.rpow_zero]
  rw [mem_singularTorusSet_iff, Set.mem_ofPred_eq, ← nonpos_iff_eq_zero, Filter.limsup_le_iff]
  constructor
  · intro hx y hy
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · filter_upwards with N
      exact ENNReal.ofReal_lt_top
    · have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy.ne' hy_top
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hy_pos
      have hk_enn : ENNReal.ofReal (1 / ((k : ℝ) + 1)) < y := by
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hy_top]
        exact hk
      filter_upwards [mem_badTorusSet_iff.mp (hx k), Filter.eventually_ge_atTop 1] with N hNlt hN1
      have hNpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _
      have hprod : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * torusPsi x N < 1 / ((k : ℝ) + 1) := by
        calc
          (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * torusPsi x N
              < (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
                  (1 / ((k : ℝ) + 1) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) :=
                mul_lt_mul_of_pos_left hNlt hNpow_pos
          _ = 1 / ((k : ℝ) + 1) *
                ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by ring
          _ = 1 / ((k : ℝ) + 1) := by rw [hmul_inv N hN1, mul_one]
      have hof : ENNReal.ofReal ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * torusPsi x N) <
          ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hprod
      exact hof.trans hk_enn
  · intro hx k
    rw [mem_badTorusSet_iff]
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    filter_upwards [hx _ hpos, Filter.eventually_ge_atTop 1] with N hNlt hN1
    have hlt_real : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * torusPsi x N < 1 / ((k : ℝ) + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hNlt
    have hNpow_neg_pos : 0 < (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _
    calc
      torusPsi x N = 1 * torusPsi x N := (one_mul _).symm
      _ = ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) * torusPsi x N := by
        rw [mul_comm ((N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))), hmul_inv N hN1]
      _ = (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * torusPsi x N) := by
        ring
      _ < (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (1 / ((k : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hlt_real hNpow_neg_pos
      _ = 1 / ((k : ℝ) + 1) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := mul_comm _ _

end TorusSingularLocus

/-! ### Haar measure preservation and measure-zero singular locus -/

section TorusMeasureZero

/-- For `1 ≤ q`, multiplication by `q` preserves the Haar probability measure on `UnitAddCircle`.
-/
theorem measurePreserving_nsmul_unitAddCircle {q : ℕ} (hq : 1 ≤ q) :
    MeasurePreserving (fun x : UnitAddCircle ↦ q • x) volume volume := by
  let φ : UnitAddCircle →+ UnitAddCircle := nsmulAddMonoidHom q
  have hcont : Continuous φ := continuous_nsmul q
  have hmeas : Measurable φ := hcont.measurable
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨((y.out / (q : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change q • ((y.out / (q : ℝ) : ℝ) : UnitAddCircle) = y
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hq_ne]
    exact QuotientAddGroup.out_eq' y
  have : Measure.IsAddHaarMeasure (volume.map φ) :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure volume φ hcont hsurj
  exact ⟨hmeas, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (volume.map φ) volume⟩

/-- For `1 ≤ q`, multiplication by `q` preserves the Haar probability measure on
`UnitAddTorus (Fin d)`. -/
theorem measurePreserving_nsmul_unitAddTorus (d : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    MeasurePreserving (fun x : UnitAddTorus (Fin d) ↦ q • x) volume volume :=
  MeasureTheory.volume_preserving_pi
    (α' := fun _ : Fin d ↦ UnitAddCircle) (β' := fun _ : Fin d ↦ UnitAddCircle)
    fun _ ↦ measurePreserving_nsmul_unitAddCircle hq

/-- Volume bound on `badTorusApprox d ε N` for `1 ≤ d`, `0 < ε`, and `1 ≤ N`. -/
theorem volume_badTorusApprox_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) :
    volume (badTorusApprox d ε N) ≤ ENNReal.ofReal ((2 * ε) ^ d) := by
  let r : ℝ := ε * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
  have hr_pos : 0 < r := mul_pos hε (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hball_circle :
      volume (Metric.ball (0 : UnitAddCircle) r) ≤ ENNReal.ofReal (2 * r) := by
    refine (measure_mono Metric.ball_subset_closedBall).trans ?_
    rw [AddCircle.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hball_torus :
      volume (Metric.ball (0 : UnitAddTorus (Fin d)) r) ≤
        ENNReal.ofReal ((2 * ε) ^ d * (N : ℝ)⁻¹) := by
    rw [MeasureTheory.volume_pi_ball _ hr_pos]
    calc
      ∏ _i : Fin d, volume (Metric.ball (0 : UnitAddCircle) r)
          ≤ ∏ _i : Fin d, ENNReal.ofReal (2 * r) := Finset.prod_le_prod fun _ _ ↦ hball_circle
      _ = (ENNReal.ofReal (2 * r)) ^ d := by simp
      _ = ENNReal.ofReal ((2 * r) ^ d) := (ENNReal.ofReal_pow (by positivity) d).symm
      _ = ENNReal.ofReal ((2 * ε) ^ d * (N : ℝ)⁻¹) := by
          have hscale : (N : ℝ) * (2 * r) ^ d = (2 * ε) ^ d := by
            simpa only [targetRadius_def, r, mul_assoc] using
              natCast_mul_targetRadius_pow hd (2 * ε) hN
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          congr 1
          rw [← hscale, mul_comm (N : ℝ), mul_assoc, mul_inv_cancel₀ hN_ne, mul_one]
  have hterm : ∀ q ∈ Finset.Icc 1 N,
      volume {x : UnitAddTorus (Fin d) | ‖q • x‖ < r} ≤
        ENNReal.ofReal ((2 * ε) ^ d * (N : ℝ)⁻¹) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hmp := measurePreserving_nsmul_unitAddTorus d hq1
    have hpre : {x : UnitAddTorus (Fin d) | ‖q • x‖ < r} =
        (fun x : UnitAddTorus (Fin d) ↦ q • x) ⁻¹' Metric.ball (0 : UnitAddTorus (Fin d)) r := by
      ext x
      simp [Metric.mem_ball, dist_zero_right]
    rw [hpre, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
    exact hball_torus
  calc
    volume (badTorusApprox d ε N)
        ≤ ∑ q ∈ Finset.Icc 1 N, volume {x : UnitAddTorus (Fin d) | ‖q • x‖ < r} :=
          measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ Finset.Icc 1 N, ENNReal.ofReal ((2 * ε) ^ d * (N : ℝ)⁻¹) :=
          Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 N).card : ℝ≥0∞) * ENNReal.ofReal ((2 * ε) ^ d * (N : ℝ)⁻¹) := by simp
    _ = ENNReal.ofReal (N : ℝ) * ENNReal.ofReal ((2 * ε) ^ d * (N : ℝ)⁻¹) := by
          rw [Nat.card_Icc, Nat.add_sub_cancel, ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal ((2 * ε) ^ d) := by
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1
          rw [mul_left_comm, mul_inv_cancel₀ hN_ne, mul_one]

/-- Measure bound `volume (badTorusSet d ε) ≤ ENNReal.ofReal ((2 * ε) ^ d)` for `1 ≤ d` and
`0 < ε`. -/
theorem volume_badTorusSet_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    volume (badTorusSet d ε) ≤ ENNReal.ofReal ((2 * ε) ^ d) := by
  have hfatou : volume (badTorusSet d ε) ≤
      Filter.liminf (fun N ↦ volume (badTorusApprox d ε N)) Filter.atTop :=
    (measure_mono (badTorusSet_subset_liminf_badTorusApprox d ε)).trans
      (MeasureTheory.measure_liminf_le (badTorusApprox d ε))
  have hfreq : ∃ᶠ N in Filter.atTop,
      volume (badTorusApprox d ε N) ≤ ENNReal.ofReal ((2 * ε) ^ d) :=
    ((Filter.eventually_ge_atTop 1).mono fun _ hN ↦ volume_badTorusApprox_le hd hε hN).frequently
  exact hfatou.trans (Filter.liminf_le_of_frequently_le hfreq)

/-- When `1 ≤ d`, the singular torus locus `singularTorusSet d` has Haar measure zero. -/
theorem volume_singularTorusSet_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    volume (singularTorusSet d) = 0 := by
  have hle : ∀ k : ℕ,
      volume (singularTorusSet d) ≤ ENNReal.ofReal ((2 / ((k : ℝ) + 1)) ^ d) := by
    intro k
    calc
      volume (singularTorusSet d)
          ≤ volume (badTorusSet d (1 / ((k : ℝ) + 1))) :=
            measure_mono (Set.iInter_subset _ k)
      _ ≤ ENNReal.ofReal ((2 * (1 / ((k : ℝ) + 1))) ^ d) :=
            volume_badTorusSet_le hd (by positivity)
      _ = ENNReal.ofReal ((2 / ((k : ℝ) + 1)) ^ d) := by ring_nf
  have htend_real :
      Filter.Tendsto (fun k : ℕ ↦ (2 / ((k : ℝ) + 1)) ^ d) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    have hd_ne : d ≠ 0 := by omega
    simpa [zero_pow hd_ne] using hdiv.pow d
  have htend :
      Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((2 / ((k : ℝ) + 1)) ^ d))
        Filter.atTop (nhds 0) := by
    have hcomp :
        Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((2 / ((k : ℝ) + 1)) ^ d))
          Filter.atTop (nhds (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
    simpa only [ENNReal.ofReal_zero] using hcomp
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle))
    bot_le

end TorusMeasureZero

/-! ### Lifting from the torus to `Fin d → ℝ` and full measure of `Λ^d` -/

section LiftAndFullMeasure

/-- The quotient projection `UnitAddTorus.torusMk` is measure-preserving from the half-open
product `(0, 1]^d` with restricted Lebesgue measure to `UnitAddTorus (Fin d)` with Haar
probability measure. -/
theorem measurePreserving_torusMk_restrict_Ioc (d : ℕ) :
    MeasurePreserving (UnitAddTorus.torusMk (d := Fin d))
      (volume.restrict (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1)) volume := by
  have hmp_coord :
      MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Set.Ioc 0 1)) volume := by
    simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0
  have hmp_pi := MeasureTheory.measurePreserving_pi
    (fun _ : Fin d ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
    (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    (fun _ ↦ hmp_coord)
  have hrestrict :
      Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) =
        (volume : Measure (Fin d → ℝ)).restrict
          (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) := by
    rw [volume_pi, ← Measure.restrict_pi_pi]
  rw [hrestrict, ← volume_pi] at hmp_pi
  exact hmp_pi

/-- Almost every `α : Fin d → ℝ` misses `singularTorusSet d` and hence admits a good scale
sequence when `1 ≤ d`. -/
theorem ae_exists_isGoodScaleSequence {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ α : Fin d → ℝ, ∃ c₀ : ℝ, ∃ N : ℕ → ℕ, IsGoodScaleSequence d α c₀ N := by
  let S : Set (Fin d → ℝ) := UnitAddTorus.torusMk ⁻¹' singularTorusSet d
  let C : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1
  have hC_meas : MeasurableSet C := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hSC_null : volume (S ∩ C) = 0 := by
    have hpre : (volume.restrict C) S = 0 :=
      (measurePreserving_torusMk_restrict_Ioc d).quasiMeasurePreserving.preimage_null
        (volume_singularTorusSet_eq_zero hd)
    rwa [Measure.restrict_apply' hC_meas] at hpre
  have hS_cov :
      S ⊆ ⋃ z : Fin d → ℤ, (· + fun i ↦ (z i : ℝ)) ⁻¹' (S ∩ C) := by
    intro α hα
    let z : Fin d → ℤ := fun i ↦ 1 - ⌈α i⌉
    refine Set.mem_iUnion.mpr ⟨z, ?_, ?_⟩
    · change UnitAddTorus.torusMk (α + fun i ↦ (z i : ℝ)) ∈ singularTorusSet d
      rwa [UnitAddTorus.torusMk_add_intCast]
    · intro i _
      have hceil_lt : ((⌈α i⌉ - 1 : ℤ) : ℝ) < α i := Int.lt_ceil.mp (sub_one_lt _)
      have hle_ceil : α i ≤ (⌈α i⌉ : ℝ) := Int.le_ceil (α i)
      push_cast at hceil_lt
      simp only [z, Pi.add_apply, Int.cast_sub, Int.cast_one, Set.mem_Ioc]
      exact ⟨by linarith, by linarith⟩
  have hS_null : volume S = 0 := by
    refine measure_mono_null hS_cov (measure_iUnion_null fun z ↦ ?_)
    rwa [measure_preimage_add_right]
  have hae_notMem : ∀ᵐ α : Fin d → ℝ, UnitAddTorus.torusMk α ∉ singularTorusSet d := by
    rw [ae_iff]
    simp only [not_not]
    change volume S = 0
    exact hS_null
  filter_upwards [hae_notMem] with α hα
  rw [mem_singularTorusSet_iff, not_forall] at hα
  obtain ⟨k, hk⟩ := hα
  rw [mem_badTorusSet_iff, Filter.not_eventually] at hk
  have hforall : ∀ j : ℕ, ∃ M : ℕ, j + 1 ≤ M ∧
      1 / ((k : ℝ) + 1) * (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤
        torusPsi (UnitAddTorus.torusMk α) M := fun j ↦ by
    obtain ⟨M, hM1, hM2⟩ := Filter.frequently_atTop.mp hk (j + 1)
    exact ⟨M, hM1, not_lt.mp hM2⟩
  choose N hN_ge hN_psi using hforall
  refine ⟨1 / ((k : ℝ) + 1), N, by positivity, fun j ↦ le_trans (by omega) (hN_ge j), ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun j hj ↦ le_trans hj (le_trans (Nat.le_succ j) (hN_ge j))⟩
  · intro j n hn1 hnN
    have hpsi : torusPsi (UnitAddTorus.torusMk α) (N j) ≤
        ‖n • UnitAddTorus.torusMk α‖ :=
      torusPsi_le_norm_nsmul (UnitAddTorus.torusMk α) hn1 hnN
    have hnorm : ‖n • UnitAddTorus.torusMk α‖ = torusInfNorm ((n : ℝ) • α) := by
      rw [← UnitAddTorus.torusMk_nsmul, ← Nat.cast_smul_eq_nsmul ℝ n α,
        torusInfNorm_eq_norm_torusMk]
    exact (hN_psi j).trans (hnorm ▸ hpsi)

/-- For Lebesgue almost every `α : Fin d → ℝ`, the family `1, α₁, …, α_d` is `ℚ`-linearly
independent. -/
theorem ae_linearIndependent_cons_one (d : ℕ) :
    ∀ᵐ α : Fin d → ℝ, LinearIndependent ℚ (Fin.cons (1 : ℝ) α) := by
  filter_upwards [TauCeti.ae_eq_zero_of_int_linearForm_eq_zero (ι := Fin d)] with α hα
  rw [← UnitAddTorus.isNonResonantModZ_iff_linearIndependent_cons_one,
    UnitAddTorus.isNonResonantModZ_iff]
  intro γ hγ m hm
  have hx : ((-m, γ) : ℤ × (Fin d → ℤ)) = 0 := hα (-m, γ) (by push_cast; linarith)
  exact hγ (congrArg Prod.snd hx)

/-- **Full Lebesgue measure of `Λ^d`** (`Appendix A`, `1 ≤ d`): almost every `α : Fin d → ℝ`
belongs to `NonSingularFreq d`. -/
theorem ae_mem_nonSingularFreq {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ α : Fin d → ℝ, α ∈ NonSingularFreq d := by
  filter_upwards [ae_linearIndependent_cons_one d, ae_exists_isGoodScaleSequence hd] with α h1 h2
  exact ⟨h1, h2⟩

/-- **Full Lebesgue measure of `Λ^d`** (`Appendix A`, `1 ≤ d`): the complement
`(NonSingularFreq d)ᶜ` has Lebesgue measure zero. -/
theorem volume_compl_nonSingularFreq_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    volume (NonSingularFreq d)ᶜ = 0 :=
  ae_iff.mp (ae_mem_nonSingularFreq hd)

/-- In dimension `d = 0`, `NonSingularFreq 0` is empty because `torusInfNorm` vanishes identically
on the singleton space `Fin 0 → ℝ`, while `N ^ (-1 / 0) = 1`. -/
theorem nonSingularFreq_zero : NonSingularFreq 0 = ∅ := by
  ext α
  simp only [mem_nonSingularFreq_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro _ c₀ N hN
  have h1 : 1 ≤ N 0 := hN.one_le 0
  have hle := hN.le_torusInfNorm (j := 0) (n := 1) le_rfl h1
  rw [Nat.cast_one, one_smul] at hle
  have hnorm : torusInfNorm α = 0 := by
    rw [torusInfNorm_eq_norm_torusMk, Subsingleton.elim (UnitAddTorus.torusMk α) 0, norm_zero]
  have hpow : (N 0 : ℝ) ^ (-(1 : ℝ) / ((0 : ℕ) : ℝ)) = 1 := by simp
  rw [hnorm, hpow, mul_one] at hle
  linarith [hN.pos]

end LiftAndFullMeasure

end Papers.arxiv_2606_04371
