module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.Model
public import Papers.arxiv_2603_18080.Thinning
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Orbit Templates, Projected Estimators, and Additive Invariants

This module formalizes the first half of Section 11 of Alex
Shvets, *"Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation
Bounds, and Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`) under standard Lean axioms:

1. **Permutation-equivariant channels and common support**: $S_d$-equivariance
   (`IsPermEquivariant`) on arbitrary finite $S_d$-sets and common support (`HasCommonSupport`),
   proved equivalent to finiteness of the measure-theoretic Pearson $\chi^2$ divergence
   (`hasCommonSupport_iff_chiSqDiv_lt_top`, `chiSqDiv_toMeasure_eq_of_hasCommonSupport`) so
   boundary-thinned channels such as `augGRRChannel` at $p = 1$ are seamlessly included.
2. **Canonical orbit decomposition and templates**: row-average output law $\mu$ (`rowAvgDist`),
   finite $S_d$-orbits (`permOrbitOf`, `permOrbitsFinset`), orbit masses $p_{\mathcal O}$
   (`orbitMass`), per-symbol templates and tangent score vectors (`symbolTemplate`,
   `orbitScoreVec`), and representative-independent orbit
   invariants $A_{\mathcal O}, B_{\mathcal O}$ (`orbitSumInv`, `orbitSumSq`).
3. **Proposition 11.1**: additive signal invariant $S(W)$
   (`orbitSignal`), additive pairwise $\chi^2$ budget decomposition
   (`orbit_pairwiseChiSq_eq`, `orbit_maxPairwiseChiSq_eq`), score
   covariance identity $M = d S(W) P_T$ (`orbitScoreCovMatrix_apply_eq`), unbiasedness and exact
   constant fixed-composition risk of the
   projected estimator $\widetilde\theta$ (`orbitProjectedEstimator`,
   `orbitProjectedEstimator_properties`),
   and single-orbit signal-to-budget slope (`orbit_single_slope_eq`).

## Main declarations

- `Papers.arxiv_2603_18080.IsPermEquivariant`, `Papers.arxiv_2603_18080.HasCommonSupport`,
  `Papers.arxiv_2603_18080.hasCommonSupport_iff_chiSqDiv_lt_top`
- `Papers.arxiv_2603_18080.rowAvgDist`, `Papers.arxiv_2603_18080.permOrbitOf`,
  `Papers.arxiv_2603_18080.permOrbitsFinset`, `Papers.arxiv_2603_18080.orbitMass`
- `Papers.arxiv_2603_18080.symbolTemplate`, `Papers.arxiv_2603_18080.orbitScoreVec`,
  `Papers.arxiv_2603_18080.orbitTemplate`, `Papers.arxiv_2603_18080.orbitSumInv`,
  `Papers.arxiv_2603_18080.orbitSumSq`, `Papers.arxiv_2603_18080.orbitSignal`
- `Papers.arxiv_2603_18080.orbitProjectedEstimator`,
  `Papers.arxiv_2603_18080.orbit_pairwiseChiSq_eq`,
  `Papers.arxiv_2603_18080.orbitProjectedEstimator_properties`,
  `Papers.arxiv_2603_18080.orbit_single_slope_eq`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`), Section 11
  (`\label{sec:equivariant-opt}`, Equations
  `\label{eq:orbit-template-sum}`–`\label{eq:orbit-second-moment}`,
  Proposition `\label{prop:orbit-template}`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_18080

/-! ### Permutation Equivariance and Finite Pairwise $\chi^2$ Support -/

section EquivarianceAndSupport

variable {X Y : Type*}

/-- A channel $W : \mathrm{Fin}\,d \to Y \to \mathbb{R}$ into an $S_d$-set $Y$ is
permutation-equivariant if $W(\pi x, \pi \cdot y) = W(x, y)$ for all $\pi \in S_d$,
$x \in \mathrm{Fin}\,d$, and $y \in Y$. -/
def IsPermEquivariant {d : ℕ} [MulAction (Equiv.Perm (Fin d)) Y]
    (W : Fin d → Y → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin d)) (x : Fin d) (y : Y), W (π x) (π • y) = W x y

lemma isPermEquivariant_def {d : ℕ} [MulAction (Equiv.Perm (Fin d)) Y]
    (W : Fin d → Y → ℝ) :
    IsPermEquivariant W =
      ∀ (π : Equiv.Perm (Fin d)) (x : Fin d) (y : Y), W (π x) (π • y) = W x y := by
  rfl

@[simp, grind =]
lemma isPermEquivariant_iff {d : ℕ} [MulAction (Equiv.Perm (Fin d)) Y]
    {W : Fin d → Y → ℝ} :
    IsPermEquivariant W ↔
      ∀ (π : Equiv.Perm (Fin d)) (x : Fin d) (y : Y), W (π x) (π • y) = W x y := by
  rfl

lemma IsPermEquivariant.apply {d : ℕ} [MulAction (Equiv.Perm (Fin d)) Y]
    {W : Fin d → Y → ℝ} (h : IsPermEquivariant W)
    (π : Equiv.Perm (Fin d)) (x : Fin d) (y : Y) :
    W (π x) (π • y) = W x y :=
  h π x y

lemma IsPermEquivariant.apply_smul {d : ℕ} [MulAction (Equiv.Perm (Fin d)) Y]
    {W : Fin d → Y → ℝ} (h : IsPermEquivariant W)
    (π : Equiv.Perm (Fin d)) (x : Fin d) (y : Y) :
    W x (π • y) = W (π.symm x) y := by
  have h1 := h π (π.symm x) y
  rwa [π.apply_symm_apply] at h1

/-- `augGRRChannel d p lam` satisfies `HasCommonSupport` for all $p \in \mathbb{R}$ and
$\lambda > 0$ (including the boundary $p = 1$ where `none` has common zero mass). -/
theorem augGRRChannel_hasCommonSupport {d : ℕ} (hd : 1 ≤ d) (p : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasCommonSupport (augGRRChannel d p lam) := by
  have hden := grrDen_pos hd hlam
  intro a b o hbo
  cases o with
  | none => simpa [augGRRChannel_none] using hbo
  | some y =>
    simp only [augGRRChannel_some] at hbo ⊢
    have hp : p ≠ 0 := fun hp0 ↦ hbo (by simp [hp0])
    refine mul_ne_zero hp ?_
    split_ifs <;> positivity

/-- `augGRRChannel d p lam` is $S_d$-equivariant under the canonical action of `Equiv.Perm (Fin d)`
on `Option (Fin d)`. -/
theorem augGRRChannel_isPermEquivariant (d : ℕ) (p lam : ℝ) :
    IsPermEquivariant (augGRRChannel d p lam) := by
  intro π x o
  cases o with
  | none => simp [Option.smul_none]
  | some y =>
    change augGRRChannel d p lam (π x) (some (π y)) = augGRRChannel d p lam x (some y)
    simp only [augGRRChannel_some, π.injective.eq_iff]

private lemma toMeasure_singleton_eq_ofReal [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (x : X) (y : Y) :
    (hW.toMeasure x) {y} = ENNReal.ofReal (W x y) := by
  rw [← hW.measureReal_toMeasure_singleton x y, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Under `HasCommonSupport`, the measure-theoretic Pearson $\chi^2$ divergence
`chiSqDiv (hW.toMeasure b) (hW.toMeasure a)` equals `ENNReal.ofReal (pairwiseChiSq W a b)`
with zero division-by-zero discrepancy. -/
theorem chiSqDiv_toMeasure_eq_of_hasCommonSupport [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W)
    (hcs : HasCommonSupport W) (a b : X) :
    chiSqDiv (hW.toMeasure b) (hW.toMeasure a) = ENNReal.ofReal (pairwiseChiSq W a b) := by
  set μ := hW.toMeasure b
  set ν := hW.toMeasure a
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hνy : ν {y} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hy)) hs
    have hay : W a y = 0 := by
      rw [← hW.measureReal_toMeasure_singleton a y, Measure.real, hνy, ENNReal.toReal_zero]
    have hby : W b y = 0 := by
      by_contra hne
      exact hcs a b y hne hay
    rw [toMeasure_singleton_eq_ofReal hW b y, hby, ENNReal.ofReal_zero]
  rw [chiSqDiv_of_ac hac, lintegral_fintype, pairwiseChiSq_def,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ div_nonneg (sq_nonneg _) (hW.nonneg a y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hay : W a y = 0
  · rw [toMeasure_singleton_eq_ofReal hW a y, hay, ENNReal.ofReal_zero, mul_zero, div_zero,
      ENNReal.ofReal_zero]
  · have hay_pos : 0 < W a y := lt_of_le_of_ne (hW.nonneg a y) (Ne.symm hay)
    have hνy_ne : ν {y} ≠ 0 := by
      rw [toMeasure_singleton_eq_ofReal hW a y]
      exact (ENNReal.ofReal_pos.mpr hay_pos).ne'
    have hsing : ν {y} * μ.rnDeriv ν y = μ {y} := by
      have h1 := congr_arg (fun m : Measure Y ↦ m {y})
        (Measure.withDensity_rnDeriv_eq μ ν hac)
      rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at h1
      exact h1
    have hrn : (μ.rnDeriv ν y).toReal = W b y / W a y := by
      have h1 := congr_arg ENNReal.toReal hsing
      rw [ENNReal.toReal_mul] at h1
      change ν.real {y} * (μ.rnDeriv ν y).toReal = μ.real {y} at h1
      rw [hW.measureReal_toMeasure_singleton a y,
        hW.measureReal_toMeasure_singleton b y] at h1
      exact (eq_div_iff hay).mpr (by linarith)
    rw [hrn, toMeasure_singleton_eq_ofReal hW a y, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp

/-- `HasCommonSupport W` holds if and only if every pair of rows has finite true Pearson
$\chi^2$ divergence `chiSqDiv (hW.toMeasure b) (hW.toMeasure a) < ⊤`. -/
theorem hasCommonSupport_iff_chiSqDiv_lt_top [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) :
    HasCommonSupport W ↔ ∀ a b : X, chiSqDiv (hW.toMeasure b) (hW.toMeasure a) < ⊤ := by
  refine ⟨fun hcs a b ↦ ?_, fun hfin a b y hby hay ↦ ?_⟩
  · rw [chiSqDiv_toMeasure_eq_of_hasCommonSupport hW hcs a b]
    exact ENNReal.ofReal_lt_top
  · have hnot_ac : ¬ hW.toMeasure b ≪ hW.toMeasure a := by
      intro hac
      have hνy : (hW.toMeasure a) {y} = 0 := by
        rw [toMeasure_singleton_eq_ofReal hW a y, hay, ENNReal.ofReal_zero]
      have hμy : (hW.toMeasure b) {y} = 0 := hac hνy
      have hby_pos : 0 < W b y := lt_of_le_of_ne (hW.nonneg b y) (Ne.symm hby)
      rw [toMeasure_singleton_eq_ofReal hW b y] at hμy
      exact (ENNReal.ofReal_pos.mpr hby_pos).ne' hμy
    have htop := chiSqDiv_of_not_ac hnot_ac
    exact (lt_irrefl ⊤) (htop ▸ hfin a b)

end EquivarianceAndSupport

/-! ### Row-Average Law and Canonical Orbit Decomposition -/

section Orbits

variable {d : ℕ} {Y : Type*}

/-- Row-average output law $\mu(y) := \frac{1}{d} \sum_{x=1}^d W(x, y)$. -/
noncomputable def rowAvgDist (W : Fin d → Y → ℝ) (y : Y) : ℝ :=
  (1 / (d : ℝ)) * ∑ x : Fin d, W x y

lemma rowAvgDist_def (W : Fin d → Y → ℝ) :
    rowAvgDist W = fun y ↦ (1 / (d : ℝ)) * ∑ x : Fin d, W x y := by
  rfl

@[simp, grind =]
lemma rowAvgDist_apply (W : Fin d → Y → ℝ) (y : Y) :
    rowAvgDist W y = (1 / (d : ℝ)) * ∑ x : Fin d, W x y := by
  rfl

lemma rowAvgDist_nonneg [Fintype Y] {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (y : Y) :
    0 ≤ rowAvgDist W y :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg d)) (Finset.sum_nonneg fun x _ ↦ hW.nonneg x y)

lemma sum_rowAvgDist_eq_one [Fintype Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) :
    ∑ y : Y, rowAvgDist W y = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [rowAvgDist_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hW.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_div_mul_cancel hd0]

theorem isProbDist_rowAvgDist [Fintype Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) :
    IsProbDist (rowAvgDist W) :=
  isProbDist_iff.mpr ⟨rowAvgDist_nonneg hW, sum_rowAvgDist_eq_one hd hW⟩

/-- $S_d$-invariance of the row-average output law $\mu(\pi \cdot y) = \mu(y)$. -/
theorem rowAvgDist_smul [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ}
    (heq : IsPermEquivariant W) (π : Equiv.Perm (Fin d)) (y : Y) :
    rowAvgDist W (π • y) = rowAvgDist W y := by
  simp only [rowAvgDist_apply]
  congr 1
  simp_rw [heq.apply_smul]
  exact Equiv.sum_comp π.symm (fun x ↦ W x y)

lemma rowAvgDist_eq_zero_iff [Fintype Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (y : Y) :
    rowAvgDist W y = 0 ↔ ∀ x : Fin d, W x y = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [rowAvgDist_apply, mul_eq_zero, one_div, inv_eq_zero, eq_false hd_pos.ne', false_or,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hW.nonneg x y]
  simp

lemma rowAvgDist_pos_iff_forall_pos [Fintype Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W) (y : Y) :
    0 < rowAvgDist W y ↔ ∀ x : Fin d, 0 < W x y := by
  refine ⟨fun hpos x ↦ ?_, fun hall ↦ ?_⟩
  · have hne0 : ¬ ∀ b : Fin d, W b y = 0 := by
      rw [← rowAvgDist_eq_zero_iff hd hW y]; exact hpos.ne'
    push Not at hne0
    rcases hne0 with ⟨b, hb⟩
    exact lt_of_le_of_ne (hW.nonneg x y) (hcs x b y hb).symm
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact mul_pos (one_div_pos.mpr hd_pos) (Finset.sum_pos (fun x _ ↦ hall x) hne)

/-- The $S_d$-orbit of $y \in Y$ as a finite subset of $Y$. -/
noncomputable def permOrbitOf [MulAction (Equiv.Perm (Fin d)) Y] (y : Y) :
    Finset Y :=
  have := Classical.decEq Y
  Finset.univ.image (fun π : Equiv.Perm (Fin d) ↦ π • y)

lemma permOrbitOf_def [MulAction (Equiv.Perm (Fin d)) Y] (y : Y) :
    permOrbitOf (d := d) y =
      (have := Classical.decEq Y
       Finset.univ.image (fun π : Equiv.Perm (Fin d) ↦ π • y)) := by
  rfl

@[simp, grind =]
lemma mem_permOrbitOf_iff [MulAction (Equiv.Perm (Fin d)) Y] {y y' : Y} :
    y' ∈ permOrbitOf (d := d) y ↔ ∃ π : Equiv.Perm (Fin d), π • y = y' := by
  let := Classical.decEq Y
  change y' ∈ Finset.univ.image (fun π : Equiv.Perm (Fin d) ↦ π • y) ↔ _
  simp

lemma self_mem_permOrbitOf [MulAction (Equiv.Perm (Fin d)) Y] (y : Y) :
    y ∈ permOrbitOf (d := d) y :=
  mem_permOrbitOf_iff.mpr ⟨1, one_smul _ y⟩

lemma permOrbitOf_nonempty [MulAction (Equiv.Perm (Fin d)) Y] (y : Y) :
    (permOrbitOf (d := d) y).Nonempty :=
  ⟨y, self_mem_permOrbitOf y⟩

lemma smul_mem_permOrbitOf [MulAction (Equiv.Perm (Fin d)) Y]
    (π : Equiv.Perm (Fin d)) (y : Y) :
    π • y ∈ permOrbitOf (d := d) y :=
  mem_permOrbitOf_iff.mpr ⟨π, rfl⟩

@[simp, grind =]
lemma permOrbitOf_smul [MulAction (Equiv.Perm (Fin d)) Y]
    (π : Equiv.Perm (Fin d)) (y : Y) :
    permOrbitOf (d := d) (π • y) = permOrbitOf (d := d) y := by
  ext z
  simp only [mem_permOrbitOf_iff]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ * π, by rwa [mul_smul]⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨τ * π⁻¹, by rwa [mul_smul, inv_smul_smul]⟩⟩

lemma permOrbitOf_eq_of_mem [MulAction (Equiv.Perm (Fin d)) Y] {y y' : Y}
    (hy' : y' ∈ permOrbitOf (d := d) y) :
    permOrbitOf (d := d) y' = permOrbitOf (d := d) y := by
  rcases mem_permOrbitOf_iff.mp hy' with ⟨π, rfl⟩
  exact permOrbitOf_smul π y

/-- Finite set of all $S_d$-orbits on $Y$. -/
noncomputable def permOrbitsFinset (d : ℕ) (Y : Type*) [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] : Finset (Finset Y) :=
  have := Classical.decEq Y
  Finset.univ.image (permOrbitOf (d := d))

lemma permOrbitsFinset_def (d : ℕ) (Y : Type*) [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] :
    permOrbitsFinset d Y =
      (have := Classical.decEq Y
       Finset.univ.image (permOrbitOf (d := d))) := by
  rfl

@[simp, grind =]
lemma mem_permOrbitsFinset_iff [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] {O : Finset Y} :
    O ∈ permOrbitsFinset d Y ↔ ∃ y : Y, permOrbitOf (d := d) y = O := by
  let := Classical.decEq Y
  change O ∈ Finset.univ.image (permOrbitOf (d := d)) ↔ _
  simp

lemma permOrbitOf_mem_permOrbitsFinset [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] (y : Y) :
    permOrbitOf (d := d) y ∈ permOrbitsFinset d Y :=
  mem_permOrbitsFinset_iff.mpr ⟨y, rfl⟩

lemma nonempty_of_mem_permOrbitsFinset [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    {O : Finset Y} (hO : O ∈ permOrbitsFinset d Y) :
    O.Nonempty := by
  rcases mem_permOrbitsFinset_iff.mp hO with ⟨y, rfl⟩
  exact permOrbitOf_nonempty y

lemma permOrbitOf_eq_self_of_mem [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    {O : Finset Y} (hO : O ∈ permOrbitsFinset d Y) {y : Y} (hy : y ∈ O) :
    permOrbitOf (d := d) y = O := by
  rcases mem_permOrbitsFinset_iff.mp hO with ⟨y₀, rfl⟩
  exact permOrbitOf_eq_of_mem hy

/-- Distinct $S_d$-orbits in `permOrbitsFinset d Y` are disjoint. -/
theorem pairwiseDisjoint_permOrbitsFinset [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] :
    (permOrbitsFinset d Y : Set (Finset Y)).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  exact hne ((permOrbitOf_eq_self_of_mem hO₁ hy₁).symm.trans (permOrbitOf_eq_self_of_mem hO₂ hy₂))

/-- Partition of `Finset.univ` into the disjoint union of `permOrbitsFinset d Y`. -/
theorem sum_univ_eq_sum_permOrbitsFinset [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (f : Y → ℝ) :
    ∑ y : Y, f y = ∑ O ∈ permOrbitsFinset d Y, ∑ y ∈ O, f y := by
  classical
  have huniv : (permOrbitsFinset d Y).biUnion id = (Finset.univ : Finset Y) := by
    ext y
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨permOrbitOf (d := d) y, permOrbitOf_mem_permOrbitsFinset y, self_mem_permOrbitOf y⟩
  rw [← huniv, Finset.sum_biUnion pairwiseDisjoint_permOrbitsFinset]
  rfl

/-- Orbit-stabilizer uniform averaging identity: averaging any function $f : Y \to \mathbb{R}$
over `permOrbitOf y₀` equals averaging $f(\pi \cdot y_0)$ over all $\pi \in S_d$. -/
theorem orbit_avg_eq_perm_avg [MulAction (Equiv.Perm (Fin d)) Y]
    (y₀ : Y) (f : Y → ℝ) :
    (1 / ((permOrbitOf (d := d) y₀).card : ℝ)) * ∑ y ∈ permOrbitOf (d := d) y₀, f y =
      (1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin d), f (π • y₀) := by
  classical
  let S := permOrbitOf (d := d) y₀
  let stab := Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ • y₀ = y₀)
  have hcard_eq : ∀ y ∈ S,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ π • y₀ = y)).card = stab.card := by
    intro y hy
    rcases mem_permOrbitOf_iff.mp hy with ⟨π₀, rfl⟩
    refine Finset.card_bij (fun π _ ↦ π₀⁻¹ * π)
      (fun π hπ ↦ by
        simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        rw [mul_smul, hπ, inv_smul_smul])
      (fun π₁ _ π₂ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ⟨π₀ * τ, by
        simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rw [mul_smul, hτ], inv_mul_cancel_left π₀ τ⟩)
  have hfib : ∀ g : Y → ℝ,
      ∑ π : Equiv.Perm (Fin d), g (π • y₀) = (stab.card : ℝ) * ∑ y ∈ S, g y := fun g ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin d) ↦ π • y₀)
      (t := S) (fun π _ ↦ smul_mem_permOrbitOf π y₀)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have h1 : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ π • y₀ = y), g (π • y₀) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ π • y₀ = y), g y :=
      Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
    rw [h1, Finset.sum_const, hcard_eq y hy, nsmul_eq_mul]
  have h1 := hfib (fun _ ↦ 1)
  simp only [ Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (permOrbitOf_nonempty y₀).card_pos
  have hPcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin d)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [hfib f, h1]
  dsimp only [S] at *
  have hstab_ne : (stab.card : ℝ) ≠ 0 := fun h ↦ by rw [h, zero_mul] at h1; linarith
  field_simp

/-- On any orbit $O \in \mathrm{permOrbitsFinset}\,d\,Y$, `rowAvgDist W` is constant. -/
lemma rowAvgDist_eq_on_orbit [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W) {O : Finset Y}
    (hO : O ∈ permOrbitsFinset d Y) {y₁ y₂ : Y} (hy₁ : y₁ ∈ O) (hy₂ : y₂ ∈ O) :
    rowAvgDist W y₁ = rowAvgDist W y₂ := by
  have hOeq := permOrbitOf_eq_self_of_mem hO hy₂
  rw [← hOeq] at hy₁
  rcases mem_permOrbitOf_iff.mp hy₁ with ⟨π, rfl⟩
  exact rowAvgDist_smul heq π y₂

/-- Total row-average mass $p_{\mathcal O} := \mu(\mathcal O) = \sum_{y \in \mathcal O} \mu(y)$
of a subset / orbit $O \subseteq Y$. -/
noncomputable def orbitMass (W : Fin d → Y → ℝ) (O : Finset Y) : ℝ :=
  ∑ y ∈ O, rowAvgDist W y

lemma orbitMass_def (W : Fin d → Y → ℝ) (O : Finset Y) :
    orbitMass W O = ∑ y ∈ O, rowAvgDist W y := by
  rfl

@[simp, grind =]
lemma orbitMass_apply (W : Fin d → Y → ℝ) (O : Finset Y) :
    orbitMass W O = ∑ y ∈ O, rowAvgDist W y := by
  rfl

lemma orbitMass_nonneg [Fintype Y] {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W)
    (O : Finset Y) :
    0 ≤ orbitMass W O :=
  Finset.sum_nonneg fun y _ ↦ rowAvgDist_nonneg hW y

/-- Uniformity of $\mu$ on an orbit: $p_{\mathcal O} = |\mathcal O| \mu(y)$ for every
$y \in \mathcal O$. -/
theorem orbitMass_eq_card_mul_rowAvgDist [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W) {O : Finset Y}
    (hO : O ∈ permOrbitsFinset d Y) {y : Y} (hy : y ∈ O) :
    orbitMass W O = (O.card : ℝ) * rowAvgDist W y := by
  rw [orbitMass_apply, Finset.sum_congr rfl fun z hz ↦ rowAvgDist_eq_on_orbit heq hO hz hy,
    Finset.sum_const, nsmul_eq_mul]

/-- The orbit masses sum to $1$: $\sum_{\mathcal O} p_{\mathcal O} = 1$. -/
theorem sum_orbitMass_eq_one [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (hd : 1 ≤ d) {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) :
    ∑ O ∈ permOrbitsFinset d Y, orbitMass W O = 1 := by
  simp only [orbitMass_apply, ← sum_univ_eq_sum_permOrbitsFinset]
  exact sum_rowAvgDist_eq_one hd hW

/-- Every input row $x \in \mathrm{Fin}\,d$ assigns total mass $p_{\mathcal O}$ to each orbit
$\mathcal O$ (consequence of `\label{eq:orbit-kernel}`). -/
theorem sum_orbit_channel_eq_orbitMass [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (hd : 1 ≤ d) {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W) {O : Finset Y}
    (hO : O ∈ permOrbitsFinset d Y) (x : Fin d) :
    ∑ y ∈ O, W x y = orbitMass W O := by
  obtain ⟨y₀, hy₀⟩ := nonempty_of_mem_permOrbitsFinset hO
  have hOeq := permOrbitOf_eq_self_of_mem hO hy₀
  have hcard_ne : (O.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (nonempty_of_mem_permOrbitsFinset hO).card_pos.ne'
  have hrow_eq : ∀ x₁ x₂ : Fin d, ∑ y ∈ O, W x₁ y = ∑ y ∈ O, W x₂ y := fun x₁ x₂ ↦ by
    have havg₁ := orbit_avg_eq_perm_avg (d := d) y₀ (fun y ↦ W x₁ y)
    have havg₂ := orbit_avg_eq_perm_avg (d := d) y₀ (fun y ↦ W x₂ y)
    rw [hOeq] at havg₁ havg₂
    have hperm : ∑ π : Equiv.Perm (Fin d), W x₁ (π • y₀) =
        ∑ π : Equiv.Perm (Fin d), W x₂ (π • y₀) := by
      simp_rw [heq.apply_smul]
      let σ := Equiv.swap x₁ x₂
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π ↦ ?_
      change W (π.symm x₁) y₀ = W ((σ * π).symm x₂) y₀
      have hsym : (σ * π).symm x₂ = π.symm (σ.symm x₂) := rfl
      rw [hsym, Equiv.symm_swap, Equiv.swap_apply_right]
    have hmul : (1 / (O.card : ℝ)) * ∑ y ∈ O, W x₁ y =
        (1 / (O.card : ℝ)) * ∑ y ∈ O, W x₂ y := by rw [havg₁, hperm, ← havg₂]
    exact mul_left_cancel₀ (one_div_ne_zero hcard_ne) hmul
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [orbitMass_apply]
  simp only [rowAvgDist_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x' _ ↦ hrow_eq x' x, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hd0, one_mul]

end Orbits

/-! ### Canonical Symbol Templates, Score Vectors, and Orbit Invariants -/

section TemplatesAndInvariants

variable {d : ℕ} {Y : Type*}

/-- Canonical per-symbol template $a(y)_x := W(x, y) / \mu(y)$ when $\mu(y) > 0$, defaulting to
the uninformative constant vector $1$ on common-zero symbols $\mu(y) = 0$. -/
noncomputable def symbolTemplate (W : Fin d → Y → ℝ) (y : Y) (x : Fin d) : ℝ :=
  if rowAvgDist W y = 0 then 1 else W x y / rowAvgDist W y

lemma symbolTemplate_def (W : Fin d → Y → ℝ) (y : Y) :
    symbolTemplate W y = fun x ↦ if rowAvgDist W y = 0 then 1 else W x y / rowAvgDist W y := by
  rfl

@[simp, grind =]
lemma symbolTemplate_apply (W : Fin d → Y → ℝ) (y : Y) (x : Fin d) :
    symbolTemplate W y x = if rowAvgDist W y = 0 then 1 else W x y / rowAvgDist W y := by
  rfl

/-- Canonical tangent score vector $t(y) := a(y) - \mathbf{1} \in T_d$ attached to output symbol
$y \in Y$. -/
noncomputable def orbitScoreVec (W : Fin d → Y → ℝ) (y : Y) (x : Fin d) : ℝ :=
  symbolTemplate W y x - 1

lemma orbitScoreVec_def (W : Fin d → Y → ℝ) (y : Y) :
    orbitScoreVec W y = fun x ↦ symbolTemplate W y x - 1 := by
  rfl

@[simp, grind =]
lemma orbitScoreVec_apply (W : Fin d → Y → ℝ) (y : Y) (x : Fin d) :
    orbitScoreVec W y x = symbolTemplate W y x - 1 := by
  rfl

/-- Exact kernel factorization $W(x, y) = \mu(y) a(y)_x = \mu(y)(1 + t(y)_x)$, valid on both
positive-mass and zero-mass outputs. -/
theorem channel_eq_rowAvgDist_mul_symbolTemplate [Fintype Y] (hd : 1 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (x : Fin d) (y : Y) :
    W x y = rowAvgDist W y * symbolTemplate W y x := by
  rw [symbolTemplate_apply]
  split_ifs with h0
  · rw [h0, zero_mul, (rowAvgDist_eq_zero_iff hd hW y).mp h0 x]
  · exact (mul_div_cancel₀ (W x y) h0).symm

/-- Strict positivity $a(y)_x > 0$ under `HasCommonSupport`. -/
theorem symbolTemplate_pos [Fintype Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W) (y : Y) (x : Fin d) :
    0 < symbolTemplate W y x := by
  rw [symbolTemplate_apply]
  split_ifs with h0
  · exact zero_lt_one
  · have hμ : 0 < rowAvgDist W y := lt_of_le_of_ne (rowAvgDist_nonneg hW y) (Ne.symm h0)
    exact div_pos ((rowAvgDist_pos_iff_forall_pos hd hW hcs y).mp hμ x) hμ

/-- Template normalization $\sum_{x=1}^d a(y)_x = d$ (Equation `\label{eq:orbit-template-sum}`). -/
theorem sum_symbolTemplate_eq (hd : 1 ≤ d) (W : Fin d → Y → ℝ) (y : Y) :
    ∑ x : Fin d, symbolTemplate W y x = (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [symbolTemplate_apply]
  split_ifs with h0
  · simp
  · rw [← Finset.sum_div]
    have hsum : ∑ x : Fin d, W x y = (d : ℝ) * rowAvgDist W y := by
      rw [rowAvgDist_apply, ← mul_assoc, mul_one_div_cancel hd0, one_mul]
    rw [hsum, mul_div_cancel_right₀ _ h0]

/-- Every score vector $t(y)$ lies in the simplex tangent space $T_d$. -/
theorem orbitScoreVec_mem_simplexTangent (hd : 1 ≤ d) (W : Fin d → Y → ℝ) (y : Y) :
    orbitScoreVec W y ∈ SimplexTangent d := by
  rw [mem_simplexTangent_iff]
  simp only [orbitScoreVec_apply, Finset.sum_sub_distrib, sum_symbolTemplate_eq hd,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self]

/-- $S_d$-equivariance of `symbolTemplate`: $a(\pi \cdot y)_x = a(y)_{\pi^{-1} x}$. -/
theorem symbolTemplate_smul [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ}
    (heq : IsPermEquivariant W) (π : Equiv.Perm (Fin d)) (y : Y) (x : Fin d) :
    symbolTemplate W (π • y) x = symbolTemplate W y (π.symm x) := by
  simp only [symbolTemplate_apply, rowAvgDist_smul heq, heq.apply_smul]

/-- $S_d$-equivariance of `orbitScoreVec`: $t(\pi \cdot y)_x = t(y)_{\pi^{-1} x}$. -/
theorem orbitScoreVec_smul [MulAction (Equiv.Perm (Fin d)) Y] {W : Fin d → Y → ℝ}
    (heq : IsPermEquivariant W) (π : Equiv.Perm (Fin d)) (y : Y) (x : Fin d) :
    orbitScoreVec W (π • y) x = orbitScoreVec W y (π.symm x) := by
  simp only [orbitScoreVec_apply, symbolTemplate_smul heq]

/-- Canonical chosen representative $y_{\mathcal O} \in \mathcal O$ of a nonempty finite subset. -/
noncomputable def orbitRep (O : Finset Y) (hO : O.Nonempty) : Y :=
  hO.choose

lemma orbitRep_def (O : Finset Y) (hO : O.Nonempty) :
    orbitRep O hO = hO.choose := by
  rfl

lemma orbitRep_mem (O : Finset Y) (hO : O.Nonempty) :
    orbitRep O hO ∈ O :=
  hO.choose_spec

/-- Orbit template $a^{(\mathcal O)} := a(y_{\mathcal O})$ associated with a nonempty orbit. -/
noncomputable def orbitTemplate (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty)
    (x : Fin d) : ℝ :=
  symbolTemplate W (orbitRep O hO) x

lemma orbitTemplate_def (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) :
    orbitTemplate W O hO = symbolTemplate W (orbitRep O hO) := by
  rfl

@[simp, grind =]
lemma orbitTemplate_apply (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) (x : Fin d) :
    orbitTemplate W O hO x = symbolTemplate W (orbitRep O hO) x := by
  rfl

/-- Reciprocal-sum orbit invariant $A_{\mathcal O} := \sum_{x=1}^d 1 / a^{(\mathcal O)}_x$. -/
noncomputable def orbitSumInv (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) : ℝ :=
  ∑ x : Fin d, 1 / orbitTemplate W O hO x

lemma orbitSumInv_def (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) :
    orbitSumInv W O hO = ∑ x : Fin d, 1 / orbitTemplate W O hO x := by
  rfl

/-- Squared-norm orbit invariant $B_{\mathcal O} := \sum_{x=1}^d (a^{(\mathcal O)}_x)^2$. -/
noncomputable def orbitSumSq (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) : ℝ :=
  ∑ x : Fin d, (orbitTemplate W O hO x) ^ 2

lemma orbitSumSq_def (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) :
    orbitSumSq W O hO = ∑ x : Fin d, (orbitTemplate W O hO x) ^ 2 := by
  rfl

lemma orbitTemplate_pos [Fintype Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W) (O : Finset Y) (hO : O.Nonempty)
    (x : Fin d) :
    0 < orbitTemplate W O hO x :=
  symbolTemplate_pos hd hW hcs (orbitRep O hO) x

/-- Equation `\label{eq:orbit-template-sum}` on `orbitTemplate`:
$\sum_{x=1}^d a^{(\mathcal O)}_x = d$. -/
theorem sum_orbitTemplate_eq (hd : 1 ≤ d) (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) :
    ∑ x : Fin d, orbitTemplate W O hO x = (d : ℝ) :=
  sum_symbolTemplate_eq hd W (orbitRep O hO)

/-- Representative independence of $A_{\mathcal O}$: for every $y \in \mathcal O$,
$\sum_{x=1}^d 1 / a(y)_x = A_{\mathcal O}$. -/
theorem sum_inv_symbolTemplate_eq_orbitSumInv [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W) {O : Finset Y}
    (hO_mem : O ∈ permOrbitsFinset d Y) (hO : O.Nonempty) {y : Y} (hy : y ∈ O) :
    ∑ x : Fin d, 1 / symbolTemplate W y x = orbitSumInv W O hO := by
  have hrep : permOrbitOf (d := d) (orbitRep O hO) = O :=
    permOrbitOf_eq_self_of_mem hO_mem (orbitRep_mem O hO)
  rw [← hrep] at hy
  rcases mem_permOrbitOf_iff.mp hy with ⟨π, rfl⟩
  simp_rw [symbolTemplate_smul heq, orbitSumInv_def, orbitTemplate_apply]
  exact Equiv.sum_comp π.symm (fun x ↦ 1 / symbolTemplate W (orbitRep O hO) x)

/-- Representative independence of $B_{\mathcal O}$: for every $y \in \mathcal O$,
$\sum_{x=1}^d a(y)_x^2 = B_{\mathcal O}$. -/
theorem sum_sq_symbolTemplate_eq_orbitSumSq [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W) {O : Finset Y}
    (hO_mem : O ∈ permOrbitsFinset d Y) (hO : O.Nonempty) {y : Y} (hy : y ∈ O) :
    ∑ x : Fin d, (symbolTemplate W y x) ^ 2 = orbitSumSq W O hO := by
  have hrep : permOrbitOf (d := d) (orbitRep O hO) = O :=
    permOrbitOf_eq_self_of_mem hO_mem (orbitRep_mem O hO)
  rw [← hrep] at hy
  rcases mem_permOrbitOf_iff.mp hy with ⟨π, rfl⟩
  simp_rw [symbolTemplate_smul heq, orbitSumSq_def, orbitTemplate_apply]
  exact Equiv.sum_comp π.symm (fun x ↦ (symbolTemplate W (orbitRep O hO) x) ^ 2)

/-- Norm-squared of $t(y)$ on an orbit: $\|t(y)\|_2^2 = B_{\mathcal O} - d$ for every
$y \in \mathcal O$. -/
theorem sum_sq_orbitScoreVec_eq_sub [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (hd : 1 ≤ d) {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W) {O : Finset Y}
    (hO_mem : O ∈ permOrbitsFinset d Y) (hO : O.Nonempty) {y : Y} (hy : y ∈ O) :
    ∑ x : Fin d, (orbitScoreVec W y x) ^ 2 = orbitSumSq W O hO - (d : ℝ) := by
  have hexp : ∀ x : Fin d, (orbitScoreVec W y x) ^ 2 =
      (symbolTemplate W y x) ^ 2 - 2 * symbolTemplate W y x + 1 := fun x ↦ by
    rw [orbitScoreVec_apply]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_sq_symbolTemplate_eq_orbitSumSq heq hO_mem hO hy, sum_symbolTemplate_eq hd,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Cauchy–Schwarz / AM–HM lower bound $d \le A_{\mathcal O}$ for positive templates summing to
$d$. -/
lemma le_orbitSumInv [Fintype Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W) (O : Finset Y) (hO : O.Nonempty) :
    (d : ℝ) ≤ orbitSumInv W O hO := by
  have hdiff : orbitSumInv W O hO - (d : ℝ) =
      ∑ x : Fin d, (orbitTemplate W O hO x - 1) ^ 2 / orbitTemplate W O hO x := by
    have hterm : ∀ x : Fin d, (orbitTemplate W O hO x - 1) ^ 2 / orbitTemplate W O hO x =
        1 / orbitTemplate W O hO x - 2 + orbitTemplate W O hO x := fun x ↦ by
      have hx := (orbitTemplate_pos hd hW hcs O hO x).ne'
      field_simp
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← orbitSumInv_def,
      sum_orbitTemplate_eq hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnn : 0 ≤ ∑ x : Fin d, (orbitTemplate W O hO x - 1) ^ 2 / orbitTemplate W O hO x :=
    Finset.sum_nonneg fun x _ ↦
      div_nonneg (sq_nonneg _) (orbitTemplate_pos hd hW hcs O hO x).le
  linarith

/-- Lower bound $d \le B_{\mathcal O}$, with equality iff $a^{(\mathcal O)} = \mathbf{1}$. -/
lemma le_orbitSumSq (hd : 1 ≤ d) (W : Fin d → Y → ℝ) (O : Finset Y) (hO : O.Nonempty) :
    (d : ℝ) ≤ orbitSumSq W O hO := by
  have hdiff : orbitSumSq W O hO - (d : ℝ) = ∑ x : Fin d, (orbitTemplate W O hO x - 1) ^ 2 := by
    have hterm : ∀ x : Fin d, (orbitTemplate W O hO x - 1) ^ 2 =
        (orbitTemplate W O hO x) ^ 2 - 2 * orbitTemplate W O hO x + 1 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← orbitSumSq_def, sum_orbitTemplate_eq hd, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hnn : 0 ≤ ∑ x : Fin d, (orbitTemplate W O hO x - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- $B_{\mathcal O} = d$ if and only if $a^{(\mathcal O)}_x = 1$ for every $x \in \mathrm{Fin}\,d$
(null orbit characterization). -/
theorem orbitSumSq_eq_iff_forall_eq_one (hd : 1 ≤ d) (W : Fin d → Y → ℝ) (O : Finset Y)
    (hO : O.Nonempty) :
    orbitSumSq W O hO = (d : ℝ) ↔ ∀ x : Fin d, orbitTemplate W O hO x = 1 := by
  have hdiff : orbitSumSq W O hO - (d : ℝ) = ∑ x : Fin d, (orbitTemplate W O hO x - 1) ^ 2 := by
    have hterm : ∀ x : Fin d, (orbitTemplate W O hO x - 1) ^ 2 =
        (orbitTemplate W O hO x) ^ 2 - 2 * orbitTemplate W O hO x + 1 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← orbitSumSq_def, sum_orbitTemplate_eq hd, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- On an informative orbit ($B_{\mathcal O} > d$), $d^2 < A_{\mathcal O} B_{\mathcal O}$. -/
lemma sq_lt_orbitSumInv_mul_orbitSumSq [Fintype Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W) (O : Finset Y) (hO : O.Nonempty)
    (hB : (d : ℝ) < orbitSumSq W O hO) :
    (d : ℝ) ^ 2 < orbitSumInv W O hO * orbitSumSq W O hO := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA := le_orbitSumInv hd hW hcs O hO
  nlinarith

end TemplatesAndInvariants

/-! ### Proposition 11.1: Additive Invariants and Projected Inverse Estimator -/

section PropositionOrbitTemplate

variable {d : ℕ} {Y : Type*}

/-- Total orbit signal invariant
$S(W) := \sum_{\mathcal O} p_{\mathcal O} \frac{B_{\mathcal O} - d}{d(d - 1)}$
(Equation `\label{eq:orbit-signal}`). -/
noncomputable def orbitSignal [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (W : Fin d → Y → ℝ) : ℝ :=
  ∑ O ∈ (permOrbitsFinset d Y).attach,
    orbitMass W O.1 *
      ((orbitSumSq W O.1 (nonempty_of_mem_permOrbitsFinset O.2) - (d : ℝ)) /
        ((d : ℝ) * ((d : ℝ) - 1)))

lemma orbitSignal_def [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] (W : Fin d → Y → ℝ) :
    orbitSignal W =
      ∑ O ∈ (permOrbitsFinset d Y).attach,
        orbitMass W O.1 *
          ((orbitSumSq W O.1 (nonempty_of_mem_permOrbitsFinset O.2) - (d : ℝ)) /
            ((d : ℝ) * ((d : ℝ) - 1))) := by
  rfl

lemma orbitSignal_nonneg [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) :
    0 ≤ orbitSignal W := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [orbitSignal_def]
  refine Finset.sum_nonneg fun O _ ↦ mul_nonneg (orbitMass_nonneg hW O.1) ?_
  have hB := le_orbitSumSq (by omega) W O.1 (nonempty_of_mem_permOrbitsFinset O.2)
  exact div_nonneg (by linarith) (by nlinarith)

/-- $S(W) > 0$ holds if and only if at least one positive-mass orbit is informative
($B_{\mathcal O} > d$). -/
theorem orbitSignal_pos_iff [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) :
    0 < orbitSignal W ↔
      ∃ (O : Finset Y) (hO : O ∈ permOrbitsFinset d Y),
        0 < orbitMass W O ∧ (d : ℝ) < orbitSumSq W O (nonempty_of_mem_permOrbitsFinset hO) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  rw [orbitSignal_def, Finset.sum_pos_iff_of_nonneg fun O _ ↦
    mul_nonneg (orbitMass_nonneg hW O.1) (div_nonneg
      (sub_nonneg.mpr (le_orbitSumSq (by omega) W O.1 (nonempty_of_mem_permOrbitsFinset O.2)))
      hden.le)]
  constructor
  · rintro ⟨⟨O, hO⟩, -, hpos⟩
    refine ⟨O, hO, ?_, ?_⟩
    · by_contra hm
      have hm0 : orbitMass W O = 0 := le_antisymm (not_lt.mp hm) (orbitMass_nonneg hW O)
      rw [hm0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    · by_contra hB
      have hB0 : orbitSumSq W O (nonempty_of_mem_permOrbitsFinset hO) = (d : ℝ) :=
        le_antisymm (not_lt.mp hB)
          (le_orbitSumSq (by omega) W O (nonempty_of_mem_permOrbitsFinset hO))
      rw [hB0, sub_self, zero_div, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨O, hO, hm, hB⟩
    exact ⟨⟨O, hO⟩, Finset.mem_attach _ _, mul_pos hm (div_pos (sub_pos.mpr hB) hden)⟩

private lemma perm_avg_pair_eq_offDiag_sum (hd : 2 ≤ d) {a b : Fin d} (hab : a ≠ b)
    (g : Fin d → Fin d → ℝ) (hdiag : ∀ i : Fin d, g i i = 0) :
    ((d : ℝ) * ((d : ℝ) - 1)) *
        ((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin d), g (π a) (π b)) =
      ∑ i : Fin d, ∑ j : Fin d, g i j := by
  let P := {p : Fin d × Fin d // p.1 ≠ p.2}
  let pairOf : Equiv.Perm (Fin d) → P := fun π ↦ ⟨(π a, π b), π.injective.ne hab⟩
  let stab := Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ pairOf τ = ⟨(a, b), hab⟩)
  have htrans : ∀ p : P, ∃ σ : Equiv.Perm (Fin d), σ a = p.1.1 ∧ σ b = p.1.2 := by
    rintro ⟨⟨i, j⟩, hij⟩
    let σ₁ := Equiv.swap a i
    have hb' : σ₁ b ≠ i := by
      have : σ₁ b ≠ σ₁ a := σ₁.injective.ne hab.symm
      simpa [σ₁, Equiv.swap_apply_left] using this
    let σ₂ := Equiv.swap (σ₁ b) j
    refine ⟨σ₂ * σ₁, ?_, ?_⟩
    · change σ₂ (σ₁ a) = i
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb'.symm hij]
    · change σ₂ (σ₁ b) = j
      exact Equiv.swap_apply_left (σ₁ b) j
  have hcard_eq : ∀ p : P,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ pairOf π = p)).card = stab.card := by
    intro p
    obtain ⟨σ, hσa, hσb⟩ := htrans p
    refine Finset.card_bij (fun π _ ↦ σ⁻¹ * π)
      (fun π hπ ↦ by
        dsimp only [stab, pairOf] at hπ ⊢
        rw [Finset.mem_filter_univ, Subtype.ext_iff, Prod.ext_iff] at hπ ⊢
        dsimp only at hπ ⊢
        exact ⟨by change σ.symm (π a) = a; rw [hπ.1, ← hσa, σ.symm_apply_apply],
          by change σ.symm (π b) = b; rw [hπ.2, ← hσb, σ.symm_apply_apply]⟩)
      (fun π₁ _ π₂ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ⟨σ * τ, by
        dsimp only [stab, pairOf] at hτ ⊢
        rw [Finset.mem_filter_univ, Subtype.ext_iff, Prod.ext_iff] at hτ ⊢
        dsimp only at hτ ⊢
        exact ⟨by change σ (τ a) = p.1.1; rw [hτ.1, hσa],
          by change σ (τ b) = p.1.2; rw [hτ.2, hσb]⟩, inv_mul_cancel_left σ τ⟩)
  have hfib : ∀ F : P → ℝ,
      ∑ π : Equiv.Perm (Fin d), F (pairOf π) = (stab.card : ℝ) * ∑ p : P, F p := fun F ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pairOf) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ pairOf π = p), F (pairOf π) =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ pairOf π = p), F p :=
      Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
    rw [h1, Finset.sum_const, hcard_eq p, nsmul_eq_mul]
  have h1 := hfib (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  have hP_card : (Fintype.card P : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    have hbij : Fintype.card P = (Finset.univ : Finset (Fin d)).offDiag.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun p ↦ ⟨p.1, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, p.2⟩⟩
          invFun := fun p ↦ ⟨p.1, (Finset.mem_offDiag.mp p.2).2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hbij, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have hd1 : d ≤ d * d := Nat.le_mul_self d
    rw [Nat.cast_sub hd1, Nat.cast_mul]
    ring
  have hsumP : ∑ p : P, g p.1.1 p.1.2 = ∑ i : Fin d, ∑ j : Fin d, g i j := by
    rw [← Finset.sum_product']
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
      (fun p : Fin d × Fin d ↦ p.1 ≠ p.2) (fun p ↦ g p.1 p.2)
    have hcomp : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d ↦ ¬ p.1 ≠ p.2),
        g p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have heq_p : p.1 = p.2 := not_ne_iff.mp (Finset.mem_filter.mp hp).2
        rw [heq_p, hdiag]
    rw [hcomp, add_zero] at hsplit
    rw [← hsplit, ← Finset.sum_coe_sort ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin d × Fin d ↦ p.1 ≠ p.2))]
    exact Fintype.sum_equiv
      ({ toFun := fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
         invFun := fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } :
        P ≃ {p : Fin d × Fin d //
          p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)})
      _ _ fun _ ↦ rfl
  have hF_eq : (∑ π : Equiv.Perm (Fin d), g (π a) (π b)) =
      (stab.card : ℝ) * ∑ i : Fin d, ∑ j : Fin d, g i j := by
    rw [← hsumP]
    exact hfib (fun p ↦ g p.1.1 p.1.2)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin d)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hstab_ne : (stab.card : ℝ) ≠ 0 := fun hs ↦ by rw [hs, zero_mul] at h1; linarith
  have hP_ne : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by nlinarith
  rw [hF_eq, h1, hP_card]
  field_simp

/-- **Proposition 11.1(i)**:
for every distinct input pair $a \ne b$, the pairwise $\chi^2$ divergence decomposes additively
over orbits as
$\sum_{\mathcal O} p_{\mathcal O} \frac{A_{\mathcal O} B_{\mathcal O} - d^2}{d(d-1)}$.
-/
theorem orbit_pairwiseChiSq_eq [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W)
    (heq : IsPermEquivariant W) {a b : Fin d} (hab : a ≠ b) :
    pairwiseChiSq W a b =
      ∑ O ∈ (permOrbitsFinset d Y).attach,
        orbitMass W O.1 *
          ((orbitSumInv W O.1 (nonempty_of_mem_permOrbitsFinset O.2) *
              orbitSumSq W O.1 (nonempty_of_mem_permOrbitsFinset O.2) - (d : ℝ) ^ 2) /
            ((d : ℝ) * ((d : ℝ) - 1))) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_ne : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by nlinarith
  rw [pairwiseChiSq_def, sum_univ_eq_sum_permOrbitsFinset (d := d), ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun O _ ↦ ?_
  set hO := nonempty_of_mem_permOrbitsFinset O.2
  set y₀ := orbitRep O.1 hO
  have hy₀ : y₀ ∈ O.1 := orbitRep_mem O.1 hO
  rcases eq_or_lt_of_le (orbitMass_nonneg hW O.1) with hm0 | hm_pos
  · rw [← hm0, zero_mul]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hμ0 : rowAvgDist W y = 0 := by
      have hcard_pos : (0 : ℝ) < (O.1.card : ℝ) := Nat.cast_pos.mpr hO.card_pos
      have hm_eq := orbitMass_eq_card_mul_rowAvgDist heq O.2 hy
      nlinarith
    have hz := (rowAvgDist_eq_zero_iff hd1 hW y).mp hμ0
    simp [hz a, hz b]
  · have hcard_pos : (0 : ℝ) < (O.1.card : ℝ) := Nat.cast_pos.mpr hO.card_pos
    have hm_eq := orbitMass_eq_card_mul_rowAvgDist heq O.2 hy₀
    have hμ_pos : 0 < rowAvgDist W y₀ := by nlinarith
    have hterm : ∀ y ∈ O.1, (W b y - W a y) ^ 2 / W a y =
        rowAvgDist W y₀ *
          ((symbolTemplate W y b - symbolTemplate W y a) ^ 2 / symbolTemplate W y a) := by
      intro y hy
      have hμy : rowAvgDist W y = rowAvgDist W y₀ := rowAvgDist_eq_on_orbit heq O.2 hy hy₀
      have hta_ne : symbolTemplate W y a ≠ 0 := (symbolTemplate_pos hd1 hW hcs y a).ne'
      rw [channel_eq_rowAvgDist_mul_symbolTemplate hd1 hW a y,
        channel_eq_rowAvgDist_mul_symbolTemplate hd1 hW b y, hμy]
      have hμ_ne := hμ_pos.ne'
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hOeq : permOrbitOf (d := d) y₀ = O.1 := permOrbitOf_eq_self_of_mem O.2 hy₀
    have havg := orbit_avg_eq_perm_avg (d := d) y₀
      (fun y ↦ (symbolTemplate W y b - symbolTemplate W y a) ^ 2 / symbolTemplate W y a)
    rw [hOeq] at havg
    have hscale : rowAvgDist W y₀ *
        ∑ y ∈ O.1, (symbolTemplate W y b - symbolTemplate W y a) ^ 2 / symbolTemplate W y a =
        orbitMass W O.1 *
          ((1 / (Fintype.card (Equiv.Perm (Fin d)) : ℝ)) *
            ∑ π : Equiv.Perm (Fin d),
              (symbolTemplate W (π • y₀) b - symbolTemplate W (π • y₀) a) ^ 2 /
                symbolTemplate W (π • y₀) a) := by
      rw [← havg, hm_eq]
      have hcard_ne := hcard_pos.ne'
      field_simp
    rw [hscale]
    congr 1
    simp_rw [symbolTemplate_smul heq]
    let tmpl := orbitTemplate W O.1 hO
    simp_rw [show symbolTemplate W y₀ = tmpl from (orbitTemplate_def W O.1 hO).symm]
    have hinv_sum : ∑ π : Equiv.Perm (Fin d),
        (tmpl (π.symm b) - tmpl (π.symm a)) ^ 2 / tmpl (π.symm a) =
        ∑ π : Equiv.Perm (Fin d), (tmpl (π b) - tmpl (π a)) ^ 2 / tmpl (π a) :=
      Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin d))) _ _ fun _ ↦ rfl
    rw [hinv_sum]
    have hpair := perm_avg_pair_eq_offDiag_sum hd hab
      (fun i j ↦ (tmpl j - tmpl i) ^ 2 / tmpl i) (fun i ↦ by simp)
    have hdouble : ∑ i : Fin d, ∑ j : Fin d, (tmpl j - tmpl i) ^ 2 / tmpl i =
        orbitSumInv W O.1 hO * orbitSumSq W O.1 hO - (d : ℝ) ^ 2 := by
      have hinner : ∀ i : Fin d, ∑ j : Fin d, (tmpl j - tmpl i) ^ 2 / tmpl i =
          orbitSumSq W O.1 hO * (1 / tmpl i) - 2 * (d : ℝ) + (d : ℝ) * tmpl i := fun i ↦ by
        have hti : tmpl i ≠ 0 := (orbitTemplate_pos hd1 hW hcs O.1 hO i).ne'
        rw [← Finset.sum_div]
        have hsq : ∑ j : Fin d, (tmpl j - tmpl i) ^ 2 =
            orbitSumSq W O.1 hO - 2 * tmpl i * (d : ℝ) + (d : ℝ) * (tmpl i) ^ 2 := by
          have hex : ∀ j : Fin d, (tmpl j - tmpl i) ^ 2 =
              (tmpl j) ^ 2 - 2 * tmpl i * tmpl j + (tmpl i) ^ 2 := fun _ ↦ by ring
          simp_rw [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          dsimp only [tmpl]
          rw [← orbitSumSq_def, sum_orbitTemplate_eq hd1]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hsq]
        field_simp
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [tmpl]
      rw [← orbitSumInv_def, sum_orbitTemplate_eq hd1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hdouble] at hpair
    exact eq_div_of_mul_eq hden_ne (by linarith)

/-- Because all distinct pairs $a \ne b$ share the same $\chi^2$ divergence under
$S_d$-equivariance, `maxPairwiseChiSq W` equals the additive orbit budget sum. -/
theorem orbit_maxPairwiseChiSq_eq [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W)
    (heq : IsPermEquivariant W) :
    maxPairwiseChiSq W =
      ∑ O ∈ (permOrbitsFinset d Y).attach,
        orbitMass W O.1 *
          ((orbitSumInv W O.1 (nonempty_of_mem_permOrbitsFinset O.2) *
              orbitSumSq W O.1 (nonempty_of_mem_permOrbitsFinset O.2) - (d : ℝ) ^ 2) /
            ((d : ℝ) * ((d : ℝ) - 1))) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨a, b, hab, hmax⟩ := exists_eq_maxPairwiseChiSq W
  rw [← hmax, orbit_pairwiseChiSq_eq hd hW hcs heq hab]

/-- Score covariance matrix $M_{x, x'} := \sum_{y \in Y} \mu(y) t(y)_x t(y)_{x'}$
(Equation `\label{eq:orbit-matrix}`). -/
noncomputable def orbitScoreCovMatrix [Fintype Y] (W : Fin d → Y → ℝ) (x x' : Fin d) : ℝ :=
  ∑ y : Y, rowAvgDist W y * orbitScoreVec W y x * orbitScoreVec W y x'

lemma orbitScoreCovMatrix_def [Fintype Y] (W : Fin d → Y → ℝ) :
    orbitScoreCovMatrix W =
      fun x x' ↦ ∑ y : Y, rowAvgDist W y * orbitScoreVec W y x * orbitScoreVec W y x' := by
  rfl

/-- Second-moment identity $\sum_{y \in Y} \mu(y) \|t(y)\|_2^2 = d(d - 1) S(W)$. -/
theorem sum_rowAvgDist_mul_sum_sq_orbitScoreVec [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (hd : 2 ≤ d) {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W) :
    ∑ y : Y, rowAvgDist W y * ∑ x : Fin d, (orbitScoreVec W y x) ^ 2 =
      (d : ℝ) * ((d : ℝ) - 1) * orbitSignal W := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_ne : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by nlinarith
  rw [sum_univ_eq_sum_permOrbitsFinset (d := d), ← Finset.sum_attach, orbitSignal_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ ↦ ?_
  set hO := nonempty_of_mem_permOrbitsFinset O.2
  have hcongr : ∑ y ∈ O.1, rowAvgDist W y * ∑ x : Fin d, (orbitScoreVec W y x) ^ 2 =
      ∑ y ∈ O.1, rowAvgDist W y * (orbitSumSq W O.1 hO - (d : ℝ)) :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [sum_sq_orbitScoreVec_eq_sub (by omega) heq O.2 hO hy]
  rw [hcongr, ← Finset.sum_mul, ← orbitMass_apply]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- Conditional score second moment $\mathbb{E}_u \|t(Y)\|_2^2 = d(d - 1) S(W)$
(Equation `\label{eq:orbit-second-moment}`), independent of input $u \in \mathrm{Fin}\,d$. -/
theorem sum_channel_mul_sum_sq_orbitScoreVec [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (hd : 2 ≤ d) {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W) (u : Fin d) :
    ∑ y : Y, W u y * ∑ x : Fin d, (orbitScoreVec W y x) ^ 2 =
      (d : ℝ) * ((d : ℝ) - 1) * orbitSignal W := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_ne : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by nlinarith
  rw [sum_univ_eq_sum_permOrbitsFinset (d := d), ← Finset.sum_attach, orbitSignal_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ ↦ ?_
  set hO := nonempty_of_mem_permOrbitsFinset O.2
  have hcongr : ∑ y ∈ O.1, W u y * ∑ x : Fin d, (orbitScoreVec W y x) ^ 2 =
      ∑ y ∈ O.1, W u y * (orbitSumSq W O.1 hO - (d : ℝ)) :=
    Finset.sum_congr rfl fun y hy ↦ by
      rw [sum_sq_orbitScoreVec_eq_sub (by omega) heq O.2 hO hy]
  rw [hcongr, ← Finset.sum_mul, sum_orbit_channel_eq_orbitMass (by omega) heq O.2 u]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp

private lemma sum_rowAvgDist_mul_orbitScoreVec_eq_zero [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (heq : IsPermEquivariant W) (x : Fin d) :
    ∑ y : Y, rowAvgDist W y * orbitScoreVec W y x = 0 := by
  have hconst : ∀ x₁ x₂ : Fin d,
      ∑ y : Y, rowAvgDist W y * orbitScoreVec W y x₁ =
        ∑ y : Y, rowAvgDist W y * orbitScoreVec W y x₂ := fun x₁ x₂ ↦ by
    let π := Equiv.swap x₁ x₂
    rw [← Fintype.sum_equiv (MulAction.toPerm π) _ (fun y ↦ rowAvgDist W y * orbitScoreVec W y x₁)
      fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change rowAvgDist W (π • y) * orbitScoreVec W (π • y) x₁ = _
    rw [rowAvgDist_smul heq, orbitScoreVec_smul heq]
    have hsym : π.symm x₁ = x₂ := by
      simp [π, Equiv.symm_swap]
    rw [hsym]
  have htot : ∑ x' : Fin d, ∑ y : Y, rowAvgDist W y * orbitScoreVec W y x' = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [← Finset.mul_sum, mem_simplexTangent_iff.mp (orbitScoreVec_mem_simplexTangent hd W y),
      mul_zero]
  rw [Finset.sum_congr rfl fun x' _ ↦ hconst x' x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htot
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp htot).resolve_left hd0

/-- Score covariance identity $M = d S(W) P_T$ (Equation `\label{eq:orbit-matrix}`):
$M_{x, x'} = d S(W) (\mathbf{1}_{x = x'} - 1/d)$. -/
theorem orbitScoreCovMatrix_apply_eq [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (heq : IsPermEquivariant W) (x x' : Fin d) :
    orbitScoreCovMatrix W x x' =
      (d : ℝ) * orbitSignal W * ((if x = x' then (1 : ℝ) else 0) - 1 / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsym : ∀ (π : Equiv.Perm (Fin d)) (u v : Fin d),
      orbitScoreCovMatrix W (π u) (π v) = orbitScoreCovMatrix W u v := fun π u v ↦ by
    dsimp only [orbitScoreCovMatrix]
    rw [← Fintype.sum_equiv (MulAction.toPerm π) _
      (fun y ↦ rowAvgDist W y * orbitScoreVec W y (π u) * orbitScoreVec W y (π v)) fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change rowAvgDist W (π • y) * orbitScoreVec W (π • y) (π u) *
      orbitScoreVec W (π • y) (π v) = _
    rw [rowAvgDist_smul heq, orbitScoreVec_smul heq, orbitScoreVec_smul heq,
      π.symm_apply_apply, π.symm_apply_apply]
  have hdiag_const : ∀ u : Fin d, orbitScoreCovMatrix W u u = orbitScoreCovMatrix W x x :=
    fun u ↦ by
      have h := hsym (Equiv.swap u x) u u
      simpa [Equiv.swap_apply_left] using h.symm
  have htrace : ∑ u : Fin d, orbitScoreCovMatrix W u u =
      (d : ℝ) * ((d : ℝ) - 1) * orbitSignal W := by
    simp only [orbitScoreCovMatrix_def]
    have hmul : ∀ u : Fin d, ∀ y : Y,
        rowAvgDist W y * orbitScoreVec W y u * orbitScoreVec W y u =
          rowAvgDist W y * (orbitScoreVec W y u) ^ 2 := fun _ _ ↦ by ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact sum_rowAvgDist_mul_sum_sq_orbitScoreVec hd heq
  rw [Finset.sum_congr rfl fun u _ ↦ hdiag_const u, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htrace
  have hdiag : orbitScoreCovMatrix W x x = ((d : ℝ) - 1) * orbitSignal W :=
    mul_left_cancel₀ hd0 (by linarith)
  by_cases hxx' : x = x'
  · subst hxx'
    simp only [hdiag, ↓reduceIte]
    field_simp
  · have hoff_const : ∀ v ∈ Finset.univ.erase x,
        orbitScoreCovMatrix W x v = orbitScoreCovMatrix W x x' := fun v hv ↦ by
      have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
      let π := Equiv.swap v x'
      have hπx : π x = x := Equiv.swap_apply_of_ne_of_ne hvx.symm hxx'
      have h := hsym π x v
      simpa [hπx, π, Equiv.swap_apply_left] using h.symm
    have hrow_zero : ∑ v : Fin d, orbitScoreCovMatrix W x v = 0 := by
      simp only [orbitScoreCovMatrix_def]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [← Finset.mul_sum,
        mem_simplexTangent_iff.mp (orbitScoreVec_mem_simplexTangent (by omega) W y), mul_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      Finset.sum_congr rfl hoff_const, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdiag] at hrow_zero
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hcast] at hrow_zero
    have hoff : orbitScoreCovMatrix W x x' = -orbitSignal W :=
      mul_left_cancel₀ hd1_ne (by linarith)
    rw [hoff]
    simp only [hxx', ↓reduceIte, zero_sub]
    field_simp

/-- Conditional expectation of the score vector under row $u$:
$\mathbb{E}_u[t(Y)] = d S(W) (e_u - \mathbf{1}/d)$. -/
theorem sum_channel_mul_orbitScoreVec [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (heq : IsPermEquivariant W)
    (u a : Fin d) :
    ∑ y : Y, W u y * orbitScoreVec W y a =
      (d : ℝ) * orbitSignal W * ((if u = a then (1 : ℝ) else 0) - 1 / (d : ℝ)) := by
  have hexp : ∀ y : Y, W u y * orbitScoreVec W y a =
      rowAvgDist W y * orbitScoreVec W y a +
        rowAvgDist W y * orbitScoreVec W y u * orbitScoreVec W y a := fun y ↦ by
    rw [channel_eq_rowAvgDist_mul_symbolTemplate (by omega) hW u y]
    have h1 : symbolTemplate W y u = 1 + orbitScoreVec W y u := by
      rw [orbitScoreVec_apply]; ring
    rw [h1]
    ring
  simp_rw [hexp, Finset.sum_add_distrib,
    sum_rowAvgDist_mul_orbitScoreVec_eq_zero (by omega) heq a, zero_add]
  exact orbitScoreCovMatrix_apply_eq hd heq u a

/-- Projected unbiased inverse estimator
$\widetilde\theta = \frac{\mathbf{1}}{d} + \frac{1}{n d S(W)} \sum_{y \in Y} N_y t(y)$
(Equation `\label{eq:orbit-estimator}`). -/
noncomputable def orbitProjectedEstimator {n : ℕ} [Fintype Y]
    [MulAction (Equiv.Perm (Fin d)) Y] (W : Fin d → Y → ℝ)
    (N : ValidHist (Y := Y) n) (x : Fin d) : ℝ :=
  1 / (d : ℝ) +
    (1 / ((n : ℝ) * (d : ℝ) * orbitSignal W)) * ∑ y : Y, (N.1 y : ℝ) * orbitScoreVec W y x

lemma orbitProjectedEstimator_def {n : ℕ} [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (W : Fin d → Y → ℝ) (N : ValidHist (Y := Y) n) :
    orbitProjectedEstimator W N = fun x ↦
      1 / (d : ℝ) +
        (1 / ((n : ℝ) * (d : ℝ) * orbitSignal W)) *
          ∑ y : Y, (N.1 y : ℝ) * orbitScoreVec W y x := by
  rfl

@[simp, grind =]
lemma orbitProjectedEstimator_apply {n : ℕ} [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (W : Fin d → Y → ℝ) (N : ValidHist (Y := Y) n) (x : Fin d) :
    orbitProjectedEstimator W N x =
      1 / (d : ℝ) +
        (1 / ((n : ℝ) * (d : ℝ) * orbitSignal W)) *
          ∑ y : Y, (N.1 y : ℝ) * orbitScoreVec W y x := by
  rfl

private noncomputable def orbitUserScore [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y]
    (W : Fin d → Y → ℝ) (y : Y) (a : Fin d) : ℝ :=
  1 / (d : ℝ) + (1 / ((d : ℝ) * orbitSignal W)) * orbitScoreVec W y a

private lemma orbitProjectedEstimator_tupleToHist {n : ℕ} [Fintype Y] [DecidableEq Y]
    [MulAction (Equiv.Perm (Fin d)) Y] (hn : 1 ≤ n) (W : Fin d → Y → ℝ)
    (y : Fin n → Y) (a : Fin d) :
    orbitProjectedEstimator W (tupleToHist y) a =
      (1 / (n : ℝ)) * ∑ i : Fin n, orbitUserScore W (y i) a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [orbitUserScore, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    sum_tuple_eq_sum_tupleToHist y (fun z ↦ orbitScoreVec W z a), orbitProjectedEstimator_apply]
  field_simp

/-- **Proposition 11.1(ii)**: when $S(W) > 0$, `orbitProjectedEstimator W` sums to $1$
($\widetilde\theta - \theta \in T_d$), is unbiased, and has exact constant fixed-composition risk
$\frac{d - 1}{n d} \left(\frac{1}{S(W)} - 1\right)$. -/
theorem orbitProjectedEstimator_properties {n : ℕ} [Fintype Y] [DecidableEq Y]
    [MulAction (Equiv.Perm (Fin d)) Y] (hd : 2 ≤ d) (hn : 1 ≤ n)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (heq : IsPermEquivariant W)
    (hS : 0 < orbitSignal W) (x : Fin n → Fin d) :
    (∀ N : ValidHist (Y := Y) n,
      (∑ a : Fin d, orbitProjectedEstimator W N a = 1) ∧
        (orbitProjectedEstimator W N - empiricalComp x ∈ SimplexTangent d)) ∧
    (∀ a : Fin d, fixedCompMean W x (orbitProjectedEstimator W) a = empiricalComp x a) ∧
    fixedCompSqRisk W x (orbitProjectedEstimator W) =
      (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (1 / orbitSignal W - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS0 : orbitSignal W ≠ 0 := hS.ne'
  have hsum_one : ∀ N : ValidHist (Y := Y) n,
      ∑ a : Fin d, orbitProjectedEstimator W N a = 1 := fun N ↦ by
    simp only [orbitProjectedEstimator_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hd0, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_zero fun y _ ↦ by
      rw [← Finset.mul_sum,
        mem_simplexTangent_iff.mp (orbitScoreVec_mem_simplexTangent (by omega) W y), mul_zero],
      mul_zero, add_zero]
  have hunb : ∀ u a : Fin d, ∑ z : Y, W u z * orbitUserScore W z a = if u = a then 1 else 0 :=
    fun u a ↦ by
      simp only [orbitUserScore, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hW.sum_eq_one u, one_mul]
      have hpull : ∑ z : Y, W u z * ((1 / ((d : ℝ) * orbitSignal W)) * orbitScoreVec W z a) =
          (1 / ((d : ℝ) * orbitSignal W)) * ∑ z : Y, W u z * orbitScoreVec W z a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, sum_channel_mul_orbitScoreVec hd hW heq u a]
      field_simp
      ring
  refine ⟨fun N ↦ ⟨hsum_one N, ?_⟩, fun a ↦ ?_, ?_⟩
  · rw [mem_simplexTangent_iff]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum_one N,
      (empiricalComp_mem_simplexSet hn x).2, sub_self]
  · exact fixedCompMean_additive hW x (orbitProjectedEstimator W) (orbitUserScore W)
      (fun y b ↦ orbitProjectedEstimator_tupleToHist hn W y b) hunb a
  · rw [fixedCompSqRisk_additive hW x (orbitProjectedEstimator W) (orbitUserScore W)
      (fun y b ↦ orbitProjectedEstimator_tupleToHist hn W y b) hunb]
    have hsq_user : ∀ u : Fin d,
        ∑ z : Y, W u z * ∑ a : Fin d, (orbitUserScore W z a) ^ 2 =
          1 / (d : ℝ) + ((d : ℝ) - 1) / ((d : ℝ) * orbitSignal W) := fun u ↦ by
      have hnorm : ∀ z : Y, ∑ a : Fin d, (orbitUserScore W z a) ^ 2 =
          1 / (d : ℝ) +
            (1 / ((d : ℝ) * orbitSignal W)) ^ 2 * ∑ a : Fin d, (orbitScoreVec W z a) ^ 2 :=
        fun z ↦ by
          have hex : ∀ a : Fin d, (orbitUserScore W z a) ^ 2 =
              (1 / (d : ℝ)) ^ 2 +
                2 * (1 / (d : ℝ)) * (1 / ((d : ℝ) * orbitSignal W)) * orbitScoreVec W z a +
                (1 / ((d : ℝ) * orbitSignal W)) ^ 2 * (orbitScoreVec W z a) ^ 2 :=
            fun a ↦ by simp only [orbitUserScore]; ring
          simp_rw [hex, Finset.sum_add_distrib, ← Finset.mul_sum,
            mem_simplexTangent_iff.mp (orbitScoreVec_mem_simplexTangent (by omega) W z), mul_zero,
            add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      simp_rw [hnorm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hW.sum_eq_one u, one_mul]
      have hpull : ∑ z : Y, W u z *
            ((1 / ((d : ℝ) * orbitSignal W)) ^ 2 * ∑ a : Fin d, (orbitScoreVec W z a) ^ 2) =
          (1 / ((d : ℝ) * orbitSignal W)) ^ 2 *
            ∑ z : Y, W u z * ∑ a : Fin d, (orbitScoreVec W z a) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, sum_channel_mul_sum_sq_orbitScoreVec hd heq u]
      field_simp
    simp_rw [hsq_user, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

/-- **Proposition 11.1(iii)**:
if $W$ is supported on a single informative orbit $\mathcal O$ ($B_{\mathcal O} > d$), then for
every $a \ne b$, $S(W) / \chi^2(W(\cdot \mid b) \,\|\, W(\cdot \mid a)) =
(B_{\mathcal O} - d) / (A_{\mathcal O} B_{\mathcal O} - d^2)$. -/
theorem orbit_single_slope_eq [Fintype Y] [MulAction (Equiv.Perm (Fin d)) Y] (hd : 2 ≤ d)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hcs : HasCommonSupport W)
    (heq : IsPermEquivariant W) {O : Finset Y} (hO_mem : O ∈ permOrbitsFinset d Y)
    (hsupp : ∀ O' ∈ permOrbitsFinset d Y, O' ≠ O → orbitMass W O' = 0)
    (hB : (d : ℝ) < orbitSumSq W O (nonempty_of_mem_permOrbitsFinset hO_mem))
    {a b : Fin d} (hab : a ≠ b) :
    let hO := nonempty_of_mem_permOrbitsFinset hO_mem
    orbitSignal W / pairwiseChiSq W a b =
      (orbitSumSq W O hO - (d : ℝ)) /
        (orbitSumInv W O hO * orbitSumSq W O hO - (d : ℝ) ^ 2) := by
  classical
  intro hO
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_ne : (d : ℝ) * ((d : ℝ) - 1) ≠ 0 := by nlinarith
  have hm1 : orbitMass W O = 1 := by
    have htot := sum_orbitMass_eq_one (by omega) hW
    rw [← Finset.add_sum_erase _ _ hO_mem,
      Finset.sum_eq_zero fun O' hO' ↦
        hsupp O' (Finset.mem_erase.mp hO').2 (Finset.mem_erase.mp hO').1,
      add_zero] at htot
    exact htot
  have hsingle : ∀ g : {S // S ∈ permOrbitsFinset d Y} → ℝ,
      ∑ S ∈ (permOrbitsFinset d Y).attach, orbitMass W S.1 * g S = g ⟨O, hO_mem⟩ := fun g ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨O, hO_mem⟩),
      Finset.sum_eq_zero fun S hS ↦ by
        have hne : S.1 ≠ O := fun heqS ↦ (Finset.mem_erase.mp hS).1 (Subtype.ext heqS)
        rw [hsupp S.1 S.2 hne, zero_mul],
      add_zero, hm1, one_mul]
  have hsig : orbitSignal W = (orbitSumSq W O hO - (d : ℝ)) / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [orbitSignal_def]
    exact hsingle _
  have hchi : pairwiseChiSq W a b =
      (orbitSumInv W O hO * orbitSumSq W O hO - (d : ℝ) ^ 2) / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [orbit_pairwiseChiSq_eq hd hW hcs heq hab]
    exact hsingle _
  have hAB_pos : 0 < orbitSumInv W O hO * orbitSumSq W O hO - (d : ℝ) ^ 2 :=
    sub_pos.mpr (sq_lt_orbitSumInv_mul_orbitSumSq (by omega) hW hcs O hO hB)
  have hAB_ne := hAB_pos.ne'
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [hsig, hchi]
  field_simp

end PropositionOrbitTemplate

end Papers.arxiv_2603_18080
