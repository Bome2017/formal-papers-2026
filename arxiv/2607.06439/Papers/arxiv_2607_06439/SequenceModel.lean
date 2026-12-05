module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, Â. Macedo, "On a
   measure-theoretic reading of $\beta$-Gr\"uss-type inequalities", arXiv:2607.06439,
   https://arxiv.org/abs/2607.06439, DOI: https://doi.org/10.1007/s40324-026-00441-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.06439/README.md.
-/

public import Papers.arxiv_2607_06439.AtomicMeasure
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Canonical Weighted Sequence-Space Model of $L^p(\mu_\beta)$

This module formalizes Section 3 of `beta_revised.tex`
(Proposition `prop:atomic-lp-model` at lines 747--798 and Remark `rem:Cardoso-Lp-reduction` at
lines 826--864): the isometric linear isomorphism identifying $L^p(\mu_\beta)$ with the $L^p$-direct
sum $\ell^p(I_b, w_b) \oplus_p \ell^p(I_a, w_a)$ supported on the positive-weight active index
sets $I_b = \{k \in \mathbb{N} : w_{b,k} > 0\}$ and $I_a = \{k \in \mathbb{N} : w_{a,k} > 0\}$,
the explicit $L^p$ and $L^\infty$ norm formulas, invariance under modifying values at $s_0$, and
the stationary-endpoint counterexample at $a = 0 < b$ for Jackson $\beta$-grids.

## Main declarations

- `Papers.«arxiv-2607.06439».BetaGrid.rightWeightMeasure`,
  `Papers.«arxiv-2607.06439».BetaGrid.leftWeightMeasure`: purely atomic counting-type measures on
  $I_b$ and $I_a$ weighted by $w_{b,k}$ and $w_{a,k}$.
- `Papers.«arxiv-2607.06439».BetaGrid.lpAtomicEquiv`: Proposition `prop:atomic-lp-model`, the
  linear isometry equivalence $L^p(\mu_\beta) \simeq_{\mathrm{li}}
  L^p(I_b, w_b) \oplus_p L^p(I_a, w_a)$ for all $1 \le p \le \infty$.
- `Papers.«arxiv-2607.06439».BetaGrid.norm_lpAtomicEquiv_rpow_eq_tsum`,
  `Papers.«arxiv-2607.06439».BetaGrid.norm_lpAtomicEquiv_top`: explicit $L^p$ ($1 \le p < \infty$)
  and $L^\infty$ ($p = \infty$) norm formulas.
- `Papers.«arxiv-2607.06439».BetaGrid.lpAtomicEquiv_toLp_update_s₀`: invariance under altering a
  function at $s_0$.
- `Papers.«arxiv-2607.06439».BetaGrid.jackson_left_endpoint_integral_abs_rpow_indicator`,
  `Papers.«arxiv-2607.06439».BetaGrid.jackson_left_endpoint_orbitEval_not_surjective`:
  Remark `rem:Cardoso-Lp-reduction` endpoint counterexample at $a = 0 < b$.

## Source correspondence

Source file: `beta_revised.tex` (Section 3, Proposition
`prop:atomic-lp-model` at lines 747--798 and Remark `rem:Cardoso-Lp-reduction` at lines 826--864).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal

namespace Papers.arxiv_2607_06439

namespace BetaGrid

variable (G : BetaGrid)

/-- Purely atomic measure on the active right-orbit index set $I_b$ with masses $w_{b,k}$. -/
@[expose] noncomputable def rightWeightMeasure : Measure G.rightActiveIdx :=
  Measure.sum fun k : G.rightActiveIdx ↦ ENNReal.ofReal (G.rightWeight k.1) • Measure.dirac k

/-- Purely atomic measure on the active left-orbit index set $I_a$ with masses $w_{a,k}$. -/
@[expose] noncomputable def leftWeightMeasure : Measure G.leftActiveIdx :=
  Measure.sum fun k : G.leftActiveIdx ↦ ENNReal.ofReal (G.leftWeight k.1) • Measure.dirac k

theorem rightWeightMeasure_def :
    G.rightWeightMeasure =
      Measure.sum fun k : G.rightActiveIdx ↦
        ENNReal.ofReal (G.rightWeight k.1) • Measure.dirac k := rfl

theorem leftWeightMeasure_def :
    G.leftWeightMeasure =
      Measure.sum fun k : G.leftActiveIdx ↦
        ENNReal.ofReal (G.leftWeight k.1) • Measure.dirac k := rfl

@[simp]
theorem rightWeightMeasure_singleton (k : G.rightActiveIdx) :
    G.rightWeightMeasure {k} = ENNReal.ofReal (G.rightWeight k.1) := by
  rw [rightWeightMeasure_def, Measure.sum_apply_of_countable]
  have hterm : ∀ j : G.rightActiveIdx,
      (ENNReal.ofReal (G.rightWeight j.1) • Measure.dirac j) {k} =
        if j = k then ENNReal.ofReal (G.rightWeight k.1) else 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp_rw [hterm]
  simp

@[simp]
theorem leftWeightMeasure_singleton (k : G.leftActiveIdx) :
    G.leftWeightMeasure {k} = ENNReal.ofReal (G.leftWeight k.1) := by
  rw [leftWeightMeasure_def, Measure.sum_apply_of_countable]
  have hterm : ∀ j : G.leftActiveIdx,
      (ENNReal.ofReal (G.leftWeight j.1) • Measure.dirac j) {k} =
        if j = k then ENNReal.ofReal (G.leftWeight k.1) else 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp_rw [hterm]
  simp

theorem rightWeightMeasure_singleton_ne_zero (k : G.rightActiveIdx) :
    G.rightWeightMeasure {k} ≠ 0 := by
  rw [rightWeightMeasure_singleton]
  exact (ENNReal.ofReal_pos.mpr k.2).ne'

theorem leftWeightMeasure_singleton_ne_zero (k : G.leftActiveIdx) :
    G.leftWeightMeasure {k} ≠ 0 := by
  rw [leftWeightMeasure_singleton]
  exact (ENNReal.ofReal_pos.mpr k.2).ne'

theorem rightWeightMeasure_univ :
    G.rightWeightMeasure Set.univ = ENNReal.ofReal (G.b - G.s₀) := by
  rw [rightWeightMeasure_def, Measure.sum_apply_of_countable]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← G.rightMeasure_univ, G.rightMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  refine tsum_subtype_eq_of_support_subset
    (f := fun k : ℕ ↦ ENNReal.ofReal (G.rightWeight k)) fun k hk ↦ ?_
  by_contra hnot
  exact hk (ENNReal.ofReal_of_nonpos (not_lt.mp hnot))

theorem leftWeightMeasure_univ :
    G.leftWeightMeasure Set.univ = ENNReal.ofReal (G.s₀ - G.a) := by
  rw [leftWeightMeasure_def, Measure.sum_apply_of_countable]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← G.leftMeasure_univ, G.leftMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  refine tsum_subtype_eq_of_support_subset
    (f := fun k : ℕ ↦ ENNReal.ofReal (G.leftWeight k)) fun k hk ↦ ?_
  by_contra hnot
  exact hk (ENNReal.ofReal_of_nonpos (not_lt.mp hnot))

instance isFiniteMeasure_rightWeightMeasure : IsFiniteMeasure G.rightWeightMeasure where
  measure_univ_lt_top := by
    rw [rightWeightMeasure_univ]
    exact ENNReal.ofReal_lt_top

instance isFiniteMeasure_leftWeightMeasure : IsFiniteMeasure G.leftWeightMeasure where
  measure_univ_lt_top := by
    rw [leftWeightMeasure_univ]
    exact ENNReal.ofReal_lt_top

theorem rightNode_injective_of_active :
    Function.Injective fun k : G.rightActiveIdx ↦ G.rightNode k.1 := by
  intro j k hjk
  have hsb : G.s₀ < G.b := (G.rightWeight_pos_iff j.1).mp j.2
  exact Subtype.ext ((G.strictAnti_rightNode_of_lt hsb).injective hjk)

theorem leftNode_injective_of_active :
    Function.Injective fun k : G.leftActiveIdx ↦ G.leftNode k.1 := by
  intro j k hjk
  have has : G.a < G.s₀ := (G.leftWeight_pos_iff j.1).mp j.2
  exact Subtype.ext ((G.strictMono_leftNode_of_lt has).injective hjk)

theorem map_rightNode_rightWeightMeasure :
    Measure.map (fun k : G.rightActiveIdx ↦ G.rightNode k.1) G.rightWeightMeasure =
      G.rightMeasure := by
  have hmeas : Measurable (fun k : G.rightActiveIdx ↦ G.rightNode k.1) :=
    Measurable.of_discrete
  rw [rightWeightMeasure_def, Measure.map_sum hmeas.aemeasurable]
  ext s hs
  rw [Measure.sum_apply _ hs, G.rightMeasure_apply]
  simp only [smul_apply, Measure.map_apply hmeas hs, Measure.dirac_apply, smul_eq_mul]
  refine tsum_subtype_eq_of_support_subset
    (f := fun k : ℕ ↦ ENNReal.ofReal (G.rightWeight k) * s.indicator 1 (G.rightNode k))
    fun k hk ↦ ?_
  by_contra hnot
  exact hk (by dsimp only; rw [ENNReal.ofReal_of_nonpos (not_lt.mp hnot), zero_mul])

theorem map_leftNode_leftWeightMeasure :
    Measure.map (fun k : G.leftActiveIdx ↦ G.leftNode k.1) G.leftWeightMeasure =
      G.leftMeasure := by
  have hmeas : Measurable (fun k : G.leftActiveIdx ↦ G.leftNode k.1) :=
    Measurable.of_discrete
  rw [leftWeightMeasure_def, Measure.map_sum hmeas.aemeasurable]
  ext s hs
  rw [Measure.sum_apply _ hs, G.leftMeasure_apply]
  simp only [smul_apply, Measure.map_apply hmeas hs, Measure.dirac_apply, smul_eq_mul]
  refine tsum_subtype_eq_of_support_subset
    (f := fun k : ℕ ↦ ENNReal.ofReal (G.leftWeight k) * s.indicator 1 (G.leftNode k))
    fun k hk ↦ ?_
  by_contra hnot
  exact hk (by dsimp only; rw [ENNReal.ofReal_of_nonpos (not_lt.mp hnot), zero_mul])

theorem eLpNorm_rightMeasure (f : ℝ → ℝ) (p : ℝ≥0∞) :
    eLpNorm f p G.rightMeasure =
      eLpNorm (fun k : G.rightActiveIdx ↦ f (G.rightNode k.1)) p G.rightWeightMeasure := by
  have hmeas : Measurable (fun k : G.rightActiveIdx ↦ G.rightNode k.1) :=
    Measurable.of_discrete
  have hae : AEStronglyMeasurable f
      (Measure.map (fun k : G.rightActiveIdx ↦ G.rightNode k.1) G.rightWeightMeasure) := by
    rw [G.map_rightNode_rightWeightMeasure]
    exact (G.aestronglyMeasurable_betaMeasure f).mono_measure (Measure.le_add_right le_rfl)
  rw [← G.map_rightNode_rightWeightMeasure, eLpNorm_map_measure hae hmeas.aemeasurable]
  rfl

theorem eLpNorm_leftMeasure (f : ℝ → ℝ) (p : ℝ≥0∞) :
    eLpNorm f p G.leftMeasure =
      eLpNorm (fun k : G.leftActiveIdx ↦ f (G.leftNode k.1)) p G.leftWeightMeasure := by
  have hmeas : Measurable (fun k : G.leftActiveIdx ↦ G.leftNode k.1) :=
    Measurable.of_discrete
  have hae : AEStronglyMeasurable f
      (Measure.map (fun k : G.leftActiveIdx ↦ G.leftNode k.1) G.leftWeightMeasure) := by
    rw [G.map_leftNode_leftWeightMeasure]
    exact (G.aestronglyMeasurable_betaMeasure f).mono_measure (Measure.le_add_left le_rfl)
  rw [← G.map_leftNode_leftWeightMeasure, eLpNorm_map_measure hae hmeas.aemeasurable]
  rfl

theorem memLp_comp_rightNode {f : ℝ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p G.betaMeasure) :
    MemLp (fun k : G.rightActiveIdx ↦ f (G.rightNode k.1)) p G.rightWeightMeasure := by
  rw [memLp_iff, ← G.eLpNorm_rightMeasure]
  exact (eLpNorm_mono_measure f (Measure.le_add_right le_rfl)).trans_lt hf.eLpNorm_lt_top

theorem memLp_comp_leftNode {f : ℝ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p G.betaMeasure) :
    MemLp (fun k : G.leftActiveIdx ↦ f (G.leftNode k.1)) p G.leftWeightMeasure := by
  rw [memLp_iff, ← G.eLpNorm_leftMeasure]
  exact (eLpNorm_mono_measure f (Measure.le_add_left le_rfl)).trans_lt hf.eLpNorm_lt_top

/-- Restriction of an element of $L^p(\mu_\beta)$ to the active right-orbit sequence space
$L^p(I_b, w_b)$. -/
noncomputable def rightRestrictLp (p : ℝ≥0∞) (f : Lp ℝ p G.betaMeasure) :
    Lp ℝ p G.rightWeightMeasure :=
  (G.memLp_comp_rightNode (Lp.memLp f)).toLp
    fun k : G.rightActiveIdx ↦ (f : ℝ → ℝ) (G.rightNode k.1)

/-- Restriction of an element of $L^p(\mu_\beta)$ to the active left-orbit sequence space
$L^p(I_a, w_a)$. -/
noncomputable def leftRestrictLp (p : ℝ≥0∞) (f : Lp ℝ p G.betaMeasure) :
    Lp ℝ p G.leftWeightMeasure :=
  (G.memLp_comp_leftNode (Lp.memLp f)).toLp
    fun k : G.leftActiveIdx ↦ (f : ℝ → ℝ) (G.leftNode k.1)

private theorem eq_of_ae_eq_rightWeightMeasure {u v : G.rightActiveIdx → ℝ}
    (h : u =ᵐ[G.rightWeightMeasure] v) : u = v := by
  ext k
  by_contra hne
  have hnull : G.rightWeightMeasure {k} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hne) (ae_iff.mp h)
  exact G.rightWeightMeasure_singleton_ne_zero k hnull

private theorem eq_of_ae_eq_leftWeightMeasure {u v : G.leftActiveIdx → ℝ}
    (h : u =ᵐ[G.leftWeightMeasure] v) : u = v := by
  ext k
  by_contra hne
  have hnull : G.leftWeightMeasure {k} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hne) (ae_iff.mp h)
  exact G.leftWeightMeasure_singleton_ne_zero k hnull

@[simp]
theorem rightRestrictLp_apply (p : ℝ≥0∞) (f : Lp ℝ p G.betaMeasure) (k : G.rightActiveIdx) :
    (G.rightRestrictLp p f) k = (f : ℝ → ℝ) (G.rightNode k.1) := by
  have h := G.eq_of_ae_eq_rightWeightMeasure
    ((G.memLp_comp_rightNode (Lp.memLp f)).coeFn_toLp
      (f := fun j : G.rightActiveIdx ↦ (f : ℝ → ℝ) (G.rightNode j.1)))
  exact congrFun h k

@[simp]
theorem leftRestrictLp_apply (p : ℝ≥0∞) (f : Lp ℝ p G.betaMeasure) (k : G.leftActiveIdx) :
    (G.leftRestrictLp p f) k = (f : ℝ → ℝ) (G.leftNode k.1) := by
  have h := G.eq_of_ae_eq_leftWeightMeasure
    ((G.memLp_comp_leftNode (Lp.memLp f)).coeFn_toLp
      (f := fun j : G.leftActiveIdx ↦ (f : ℝ → ℝ) (G.leftNode j.1)))
  exact congrFun h k

private theorem betaMeasure_eq_add : G.betaMeasure = G.rightMeasure + G.leftMeasure := by
  ext s
  rw [betaMeasure_apply, add_apply, rightMeasure_apply, leftMeasure_apply]

theorem betaMeasure_singleton_rightNode_ne_zero (k : G.rightActiveIdx) :
    G.betaMeasure {G.rightNode k.1} ≠ 0 := by
  intro h0
  have hle : ENNReal.ofReal (G.rightWeight k.1) * Measure.dirac (G.rightNode k.1)
      {G.rightNode k.1} ≤ G.betaMeasure {G.rightNode k.1} := by
    rw [G.betaMeasure_apply]
    exact le_add_right
      (le_tsum (f := fun i : ℕ ↦
        ENNReal.ofReal (G.rightWeight i) * Measure.dirac (G.rightNode i) {G.rightNode k.1}) k.1)
  rw [h0, nonpos_iff_eq_zero] at hle
  simp [(ENNReal.ofReal_pos.mpr k.2).ne'] at hle

theorem betaMeasure_singleton_leftNode_ne_zero (k : G.leftActiveIdx) :
    G.betaMeasure {G.leftNode k.1} ≠ 0 := by
  intro h0
  have hle : ENNReal.ofReal (G.leftWeight k.1) * Measure.dirac (G.leftNode k.1)
      {G.leftNode k.1} ≤ G.betaMeasure {G.leftNode k.1} := by
    rw [G.betaMeasure_apply]
    exact le_add_left
      (le_tsum (f := fun i : ℕ ↦
        ENNReal.ofReal (G.leftWeight i) * Measure.dirac (G.leftNode i) {G.leftNode k.1}) k.1)
  rw [h0, nonpos_iff_eq_zero] at hle
  simp [(ENNReal.ofReal_pos.mpr k.2).ne'] at hle

theorem eq_at_rightNode_of_ae_eq_betaMeasure {f₁ f₂ : ℝ → ℝ}
    (h : f₁ =ᵐ[G.betaMeasure] f₂) (k : G.rightActiveIdx) :
    f₁ (G.rightNode k.1) = f₂ (G.rightNode k.1) := by
  by_contra hne
  have hnull : G.betaMeasure {G.rightNode k.1} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hne) (ae_iff.mp h)
  exact G.betaMeasure_singleton_rightNode_ne_zero k hnull

theorem eq_at_leftNode_of_ae_eq_betaMeasure {f₁ f₂ : ℝ → ℝ}
    (h : f₁ =ᵐ[G.betaMeasure] f₂) (k : G.leftActiveIdx) :
    f₁ (G.leftNode k.1) = f₂ (G.leftNode k.1) := by
  by_contra hne
  have hnull : G.betaMeasure {G.leftNode k.1} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hne) (ae_iff.mp h)
  exact G.betaMeasure_singleton_leftNode_ne_zero k hnull

/-- Canonical extension of sequences on $I_b$ and $I_a$ to $\mathbb{R}$ by zero off the
positive-weight orbits (and in particular at $s_0$). -/
noncomputable def extendOrbitSeqs (y : G.rightActiveIdx → ℝ)
    (z : G.leftActiveIdx → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if hr : ∃ k : G.rightActiveIdx, G.rightNode k.1 = x then y (Classical.choose hr)
  else if hl : ∃ k : G.leftActiveIdx, G.leftNode k.1 = x then z (Classical.choose hl)
  else 0

private theorem extendOrbitSeqs_rightNode (y : G.rightActiveIdx → ℝ)
    (z : G.leftActiveIdx → ℝ) (k : G.rightActiveIdx) :
    G.extendOrbitSeqs y z (G.rightNode k.1) = y k := by
  classical
  unfold extendOrbitSeqs
  split_ifs with hr
  · congr 1
    exact G.rightNode_injective_of_active (Classical.choose_spec hr)
  · exact absurd ⟨k, rfl⟩ hr
  · exact absurd ⟨k, rfl⟩ hr

private theorem extendOrbitSeqs_leftNode (y : G.rightActiveIdx → ℝ)
    (z : G.leftActiveIdx → ℝ) (k : G.leftActiveIdx) :
    G.extendOrbitSeqs y z (G.leftNode k.1) = z k := by
  classical
  unfold extendOrbitSeqs
  split_ifs with hr hl
  · obtain ⟨j, hj⟩ := hr
    exact absurd hj (G.rightNode_ne_leftNode_of_active j.2 k.2)
  · congr 1
    exact G.leftNode_injective_of_active (Classical.choose_spec hl)
  · exact absurd ⟨k, rfl⟩ hl

private theorem eLpNorm_betaMeasure_eq_max (f : ℝ → ℝ) :
    eLpNorm f ⊤ G.betaMeasure =
      max (eLpNorm (fun k : G.rightActiveIdx ↦ f (G.rightNode k.1)) ⊤ G.rightWeightMeasure)
        (eLpNorm (fun k : G.leftActiveIdx ↦ f (G.leftNode k.1)) ⊤ G.leftWeightMeasure) := by
  rw [eLpNorm_exponent_top (G.aestronglyMeasurable_betaMeasure f), G.betaMeasure_eq_add,
    eLpNormEssSup_add_measure,
    ← eLpNorm_exponent_top ((G.aestronglyMeasurable_betaMeasure f).mono_measure
      (Measure.le_add_right le_rfl)),
    ← eLpNorm_exponent_top ((G.aestronglyMeasurable_betaMeasure f).mono_measure
      (Measure.le_add_left le_rfl)),
    G.eLpNorm_rightMeasure, G.eLpNorm_leftMeasure]

private theorem eLpNorm_betaMeasure_rpow_eq_add {f : ℝ → ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm f p G.betaMeasure ^ p.toReal =
      eLpNorm (fun k : G.rightActiveIdx ↦ f (G.rightNode k.1)) p
          G.rightWeightMeasure ^ p.toReal +
        eLpNorm (fun k : G.leftActiveIdx ↦ f (G.leftNode k.1)) p
          G.leftWeightMeasure ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hae_b := G.aestronglyMeasurable_betaMeasure f
  rw [← G.eLpNorm_rightMeasure, ← G.eLpNorm_leftMeasure,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hae_b,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (hae_b.mono_measure (Measure.le_add_right le_rfl)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (hae_b.mono_measure (Measure.le_add_left le_rfl))]
  simp only [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  rw [G.betaMeasure_eq_add, lintegral_add_measure]

theorem memLp_extendOrbitSeqs {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (y : Lp ℝ p G.rightWeightMeasure) (z : Lp ℝ p G.leftWeightMeasure) :
    MemLp (G.extendOrbitSeqs y z) p G.betaMeasure := by
  rw [memLp_iff]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  by_cases hptop : p = ⊤
  · subst hptop
    rw [G.eLpNorm_betaMeasure_eq_max]
    have hr : (fun k : G.rightActiveIdx ↦ G.extendOrbitSeqs y z (G.rightNode k.1)) = y := by
      ext k; exact G.extendOrbitSeqs_rightNode y z k
    have hl : (fun k : G.leftActiveIdx ↦ G.extendOrbitSeqs y z (G.leftNode k.1)) = z := by
      ext k; exact G.extendOrbitSeqs_leftNode y z k
    rw [hr, hl]
    exact max_lt (Lp.eLpNorm_lt_top y) (Lp.eLpNorm_lt_top z)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hpow := G.eLpNorm_betaMeasure_rpow_eq_add (f := G.extendOrbitSeqs y z) hp0 hptop
    have hr : (fun k : G.rightActiveIdx ↦ G.extendOrbitSeqs y z (G.rightNode k.1)) = y := by
      ext k; exact G.extendOrbitSeqs_rightNode y z k
    have hl : (fun k : G.leftActiveIdx ↦ G.extendOrbitSeqs y z (G.leftNode k.1)) = z := by
      ext k; exact G.extendOrbitSeqs_leftNode y z k
    rw [hr, hl] at hpow
    have hpow_lt : eLpNorm (G.extendOrbitSeqs y z) p G.betaMeasure ^ p.toReal < ⊤ := by
      rw [hpow]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.rpow_lt_top_of_nonneg hp_pos.le (Lp.eLpNorm_ne_top y),
         ENNReal.rpow_lt_top_of_nonneg hp_pos.le (Lp.eLpNorm_ne_top z)⟩
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.top_rpow_of_pos hp_pos] at hpow_lt
    exact lt_irrefl ⊤ hpow_lt

theorem norm_lp_eq_norm_betaMeasure (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p G.betaMeasure) :
    ‖WithLp.toLp p (G.rightRestrictLp p f, G.leftRestrictLp p f)‖ = ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hr_mem := G.memLp_comp_rightNode (Lp.memLp f)
  have hl_mem := G.memLp_comp_leftNode (Lp.memLp f)
  by_cases hptop : p = ⊤
  · subst hptop
    rw [WithLp.prod_norm_eq_sup]
    have hr_norm : ‖(WithLp.toLp ⊤ (G.rightRestrictLp ⊤ f, G.leftRestrictLp ⊤ f)).fst‖ =
        (eLpNorm (fun k : G.rightActiveIdx ↦ (f : ℝ → ℝ) (G.rightNode k.1)) ⊤
          G.rightWeightMeasure).toReal := Lp.norm_toLp _ hr_mem
    have hl_norm : ‖(WithLp.toLp ⊤ (G.rightRestrictLp ⊤ f, G.leftRestrictLp ⊤ f)).snd‖ =
        (eLpNorm (fun k : G.leftActiveIdx ↦ (f : ℝ → ℝ) (G.leftNode k.1)) ⊤
          G.leftWeightMeasure).toReal := Lp.norm_toLp _ hl_mem
    rw [hr_norm, hl_norm, Lp.norm_def, G.eLpNorm_betaMeasure_eq_max,
      ENNReal.toReal_max hr_mem.eLpNorm_ne_top hl_mem.eLpNorm_ne_top]
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [WithLp.prod_norm_eq_add hp_pos]
    have hpow := G.eLpNorm_betaMeasure_rpow_eq_add (f := (f : ℝ → ℝ)) hp0 hptop
    have hr_norm : ‖(WithLp.toLp p (G.rightRestrictLp p f, G.leftRestrictLp p f)).fst‖ =
        (eLpNorm (fun k : G.rightActiveIdx ↦ (f : ℝ → ℝ) (G.rightNode k.1)) p
          G.rightWeightMeasure).toReal := Lp.norm_toLp _ hr_mem
    have hl_norm : ‖(WithLp.toLp p (G.rightRestrictLp p f, G.leftRestrictLp p f)).snd‖ =
        (eLpNorm (fun k : G.leftActiveIdx ↦ (f : ℝ → ℝ) (G.leftNode k.1)) p
          G.leftWeightMeasure).toReal := Lp.norm_toLp _ hl_mem
    rw [hr_norm, hl_norm, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
      ← ENNReal.toReal_add
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hr_mem.eLpNorm_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hl_mem.eLpNorm_ne_top),
      ← hpow, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, Lp.norm_def]

private theorem ae_eq_extendOrbitSeqs_of_betaMeasure (f : ℝ → ℝ) :
    G.extendOrbitSeqs (fun k : G.rightActiveIdx ↦ f (G.rightNode k.1))
      (fun k : G.leftActiveIdx ↦ f (G.leftNode k.1)) =ᵐ[G.betaMeasure] f := by
  rw [EventuallyEq, ae_iff, G.betaMeasure_apply]
  have hr : ∀ k : ℕ,
      ENNReal.ofReal (G.rightWeight k) * Measure.dirac (G.rightNode k)
        {x | ¬G.extendOrbitSeqs (fun j : G.rightActiveIdx ↦ f (G.rightNode j.1))
          (fun j : G.leftActiveIdx ↦ f (G.leftNode j.1)) x = f x} = 0 := by
    intro k
    by_cases hk : k ∈ G.rightActiveIdx
    · have heq := G.extendOrbitSeqs_rightNode
        (fun j : G.rightActiveIdx ↦ f (G.rightNode j.1))
        (fun j : G.leftActiveIdx ↦ f (G.leftNode j.1)) ⟨k, hk⟩
      rw [Measure.dirac_apply, indicator_of_notMem (by simp [heq]), mul_zero]
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hk), zero_mul]
  have hl : ∀ k : ℕ,
      ENNReal.ofReal (G.leftWeight k) * Measure.dirac (G.leftNode k)
        {x | ¬G.extendOrbitSeqs (fun j : G.rightActiveIdx ↦ f (G.rightNode j.1))
          (fun j : G.leftActiveIdx ↦ f (G.leftNode j.1)) x = f x} = 0 := by
    intro k
    by_cases hk : k ∈ G.leftActiveIdx
    · have heq := G.extendOrbitSeqs_leftNode
        (fun j : G.rightActiveIdx ↦ f (G.rightNode j.1))
        (fun j : G.leftActiveIdx ↦ f (G.leftNode j.1)) ⟨k, hk⟩
      rw [Measure.dirac_apply, indicator_of_notMem (by simp [heq]), mul_zero]
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hk), zero_mul]
  rw [tsum_congr hr, tsum_congr hl]
  simp

/-- Proposition `prop:atomic-lp-model`: for every $1 \le p \le \infty$, restriction to the
positive-weight orbits yields a linear isometry equivalence
$L^p(\mu_\beta) \simeq_{\mathrm{li}} L^p(I_b, w_b) \oplus_p L^p(I_a, w_a)$. -/
@[expose] noncomputable def lpAtomicEquiv (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p G.betaMeasure ≃ₗᵢ[ℝ]
      WithLp p (Lp ℝ p G.rightWeightMeasure × Lp ℝ p G.leftWeightMeasure) where
  toFun f := WithLp.toLp p (G.rightRestrictLp p f, G.leftRestrictLp p f)
  invFun w := (G.memLp_extendOrbitSeqs w.ofLp.1 w.ofLp.2).toLp
    (G.extendOrbitSeqs w.ofLp.1 w.ofLp.2)
  left_inv f := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    have h1 : (G.rightRestrictLp p f : G.rightActiveIdx → ℝ) =
        fun k : G.rightActiveIdx ↦ (f : ℝ → ℝ) (G.rightNode k.1) :=
      funext (G.rightRestrictLp_apply p f)
    have h2 : (G.leftRestrictLp p f : G.leftActiveIdx → ℝ) =
        fun k : G.leftActiveIdx ↦ (f : ℝ → ℝ) (G.leftNode k.1) :=
      funext (G.leftRestrictLp_apply p f)
    change G.extendOrbitSeqs (G.rightRestrictLp p f) (G.leftRestrictLp p f) =ᵐ[G.betaMeasure] f
    rw [h1, h2]
    exact G.ae_eq_extendOrbitSeqs_of_betaMeasure f
  right_inv w := by
    rw [WithLp.ext_iff]
    ext
    · filter_upwards with k
      rw [G.rightRestrictLp_apply]
      have hcoe := G.eq_at_rightNode_of_ae_eq_betaMeasure
        ((G.memLp_extendOrbitSeqs w.ofLp.1 w.ofLp.2).coeFn_toLp
          (f := G.extendOrbitSeqs w.ofLp.1 w.ofLp.2)) k
      rw [hcoe, G.extendOrbitSeqs_rightNode]
    · filter_upwards with k
      rw [G.leftRestrictLp_apply]
      have hcoe := G.eq_at_leftNode_of_ae_eq_betaMeasure
        ((G.memLp_extendOrbitSeqs w.ofLp.1 w.ofLp.2).coeFn_toLp
          (f := G.extendOrbitSeqs w.ofLp.1 w.ofLp.2)) k
      rw [hcoe, G.extendOrbitSeqs_leftNode]
  map_add' f g := by
    rw [← WithLp.toLp_add, WithLp.ext_iff]
    ext
    · filter_upwards [Lp.coeFn_add (G.rightRestrictLp p f) (G.rightRestrictLp p g)] with k hk
      change (G.rightRestrictLp p (f + g)) k =
        (G.rightRestrictLp p f + G.rightRestrictLp p g) k
      rw [hk, Pi.add_apply, G.rightRestrictLp_apply, G.rightRestrictLp_apply,
        G.rightRestrictLp_apply, G.eq_at_rightNode_of_ae_eq_betaMeasure (Lp.coeFn_add f g) k,
        Pi.add_apply]
    · filter_upwards [Lp.coeFn_add (G.leftRestrictLp p f) (G.leftRestrictLp p g)] with k hk
      change (G.leftRestrictLp p (f + g)) k =
        (G.leftRestrictLp p f + G.leftRestrictLp p g) k
      rw [hk, Pi.add_apply, G.leftRestrictLp_apply, G.leftRestrictLp_apply,
        G.leftRestrictLp_apply, G.eq_at_leftNode_of_ae_eq_betaMeasure (Lp.coeFn_add f g) k,
        Pi.add_apply]
  map_smul' c f := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul, WithLp.ext_iff]
    ext
    · filter_upwards [Lp.coeFn_smul c (G.rightRestrictLp p f)] with k hk
      change (G.rightRestrictLp p (c • f)) k = (c • G.rightRestrictLp p f) k
      rw [hk, Pi.smul_apply, G.rightRestrictLp_apply, G.rightRestrictLp_apply,
        G.eq_at_rightNode_of_ae_eq_betaMeasure (Lp.coeFn_smul c f) k, Pi.smul_apply]
    · filter_upwards [Lp.coeFn_smul c (G.leftRestrictLp p f)] with k hk
      change (G.leftRestrictLp p (c • f)) k = (c • G.leftRestrictLp p f) k
      rw [hk, Pi.smul_apply, G.leftRestrictLp_apply, G.leftRestrictLp_apply,
        G.eq_at_leftNode_of_ae_eq_betaMeasure (Lp.coeFn_smul c f) k, Pi.smul_apply]
  norm_map' f := G.norm_lp_eq_norm_betaMeasure p f

@[simp]
theorem lpAtomicEquiv_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℝ p G.betaMeasure) :
    G.lpAtomicEquiv p f = WithLp.toLp p (G.rightRestrictLp p f, G.leftRestrictLp p f) := rfl

private theorem lintegral_rpow_rightWeightMeasure {p : ℝ≥0∞} (hp_pos : 0 < p.toReal)
    (u : G.rightActiveIdx → ℝ) :
    (∫⁻ j, ‖u j‖ₑ ^ p.toReal ∂G.rightWeightMeasure) =
      ∑' k : G.rightActiveIdx, ENNReal.ofReal (G.rightWeight k.1 * |u k| ^ p.toReal) := by
  rw [rightWeightMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (Measurable.of_discrete), Real.eNorm_eq_ofReal_abs,
    smul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (u k)) hp_pos.le,
    ← ENNReal.ofReal_mul (G.rightWeight_nonneg k.1)]

private theorem lintegral_rpow_leftWeightMeasure {p : ℝ≥0∞} (hp_pos : 0 < p.toReal)
    (u : G.leftActiveIdx → ℝ) :
    (∫⁻ j, ‖u j‖ₑ ^ p.toReal ∂G.leftWeightMeasure) =
      ∑' k : G.leftActiveIdx, ENNReal.ofReal (G.leftWeight k.1 * |u k| ^ p.toReal) := by
  rw [leftWeightMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (Measurable.of_discrete), Real.eNorm_eq_ofReal_abs,
    smul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (u k)) hp_pos.le,
    ← ENNReal.ofReal_mul (G.leftWeight_nonneg k.1)]

private theorem summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (htop : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  have hcoe : (fun i ↦ ENNReal.ofReal (f i)) = fun i ↦ ((Real.toNNReal (f i) : ℝ≥0) : ℝ≥0∞) :=
    rfl
  rw [hcoe, ENNReal.tsum_coe_ne_top_iff_summable] at htop
  have hnn : (fun i ↦ (Real.toNNReal (f i) : ℝ)) = f :=
    funext fun i ↦ Real.coe_toNNReal (f i) (hf i)
  rw [← hnn]
  exact NNReal.summable_coe.mpr htop

theorem summable_rightWeight_mul_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (y : Lp ℝ p G.rightWeightMeasure) :
    Summable fun k : G.rightActiveIdx ↦ G.rightWeight k.1 * |y k| ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hlt : eLpNorm y p G.rightWeightMeasure ^ p.toReal < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp_pos.le (Lp.eLpNorm_ne_top y)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (Lp.aestronglyMeasurable y),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    G.lintegral_rpow_rightWeightMeasure hp_pos] at hlt
  exact summable_of_tsum_ofReal_ne_top
    (fun k ↦ mul_nonneg (G.rightWeight_nonneg k.1) (Real.rpow_nonneg (abs_nonneg _) _)) hlt.ne

theorem summable_leftWeight_mul_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (z : Lp ℝ p G.leftWeightMeasure) :
    Summable fun k : G.leftActiveIdx ↦ G.leftWeight k.1 * |z k| ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hlt : eLpNorm z p G.leftWeightMeasure ^ p.toReal < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp_pos.le (Lp.eLpNorm_ne_top z)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (Lp.aestronglyMeasurable z),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    G.lintegral_rpow_leftWeightMeasure hp_pos] at hlt
  exact summable_of_tsum_ofReal_ne_top
    (fun k ↦ mul_nonneg (G.leftWeight_nonneg k.1) (Real.rpow_nonneg (abs_nonneg _) _)) hlt.ne

theorem norm_rightWeightMeasure_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (y : Lp ℝ p G.rightWeightMeasure) :
    ‖y‖ ^ p.toReal = ∑' k : G.rightActiveIdx, G.rightWeight k.1 * |y k| ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hnn : ∀ k : G.rightActiveIdx, 0 ≤ G.rightWeight k.1 * |y k| ^ p.toReal :=
    fun k ↦ mul_nonneg (G.rightWeight_nonneg k.1) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Lp.norm_def, ENNReal.toReal_rpow,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (Lp.aestronglyMeasurable y),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    G.lintegral_rpow_rightWeightMeasure hp_pos,
    ← ENNReal.ofReal_tsum_of_nonneg hnn (G.summable_rightWeight_mul_rpow hp0 hptop y),
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

theorem norm_leftWeightMeasure_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (z : Lp ℝ p G.leftWeightMeasure) :
    ‖z‖ ^ p.toReal = ∑' k : G.leftActiveIdx, G.leftWeight k.1 * |z k| ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hnn : ∀ k : G.leftActiveIdx, 0 ≤ G.leftWeight k.1 * |z k| ^ p.toReal :=
    fun k ↦ mul_nonneg (G.leftWeight_nonneg k.1) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Lp.norm_def, ENNReal.toReal_rpow,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (Lp.aestronglyMeasurable z),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    G.lintegral_rpow_leftWeightMeasure hp_pos,
    ← ENNReal.ofReal_tsum_of_nonneg hnn (G.summable_leftWeight_mul_rpow hp0 hptop z),
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- Explicit $L^p$-direct-sum norm formula ($1 \le p < \infty$) on the weighted sequence product:
$\|(y, z)\|^p = \sum_{k \in I_b} w_{b,k} |y_k|^p + \sum_{k \in I_a} w_{a,k} |z_k|^p$. -/
theorem norm_lp_prod_rpow_eq_tsum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (y : Lp ℝ p G.rightWeightMeasure) (z : Lp ℝ p G.leftWeightMeasure) :
    ‖WithLp.toLp p (y, z)‖ ^ p.toReal =
      (∑' k : G.rightActiveIdx, G.rightWeight k.1 * |y k| ^ p.toReal) +
        (∑' k : G.leftActiveIdx, G.leftWeight k.1 * |z k| ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [WithLp.prod_norm_eq_add hp_pos,
    ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  exact congrArg₂ (· + ·)
    (G.norm_rightWeightMeasure_rpow hp0 hptop y) (G.norm_leftWeightMeasure_rpow hp0 hptop z)

/-- Explicit $L^p$ norm formula ($1 \le p < \infty$) for `G.lpAtomicEquiv p f`. -/
theorem norm_lpAtomicEquiv_rpow_eq_tsum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (f : Lp ℝ p G.betaMeasure) :
    ‖G.lpAtomicEquiv p f‖ ^ p.toReal =
      (∑' k : G.rightActiveIdx, G.rightWeight k.1 * |(f : ℝ → ℝ) (G.rightNode k.1)| ^ p.toReal) +
        (∑' k : G.leftActiveIdx, G.leftWeight k.1 * |(f : ℝ → ℝ) (G.leftNode k.1)| ^ p.toReal) := by
  rw [lpAtomicEquiv_apply, G.norm_lp_prod_rpow_eq_tsum hptop]
  simp

/-- Explicit $L^p$ norm formula ($1 \le p < \infty$) directly on $L^p(\mu_\beta)$. -/
theorem norm_lp_betaMeasure_rpow_eq_tsum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (f : Lp ℝ p G.betaMeasure) :
    ‖f‖ ^ p.toReal =
      (∑' k : G.rightActiveIdx, G.rightWeight k.1 * |(f : ℝ → ℝ) (G.rightNode k.1)| ^ p.toReal) +
        (∑' k : G.leftActiveIdx, G.leftWeight k.1 * |(f : ℝ → ℝ) (G.leftNode k.1)| ^ p.toReal) := by
  rw [← (G.lpAtomicEquiv p).norm_map f, G.norm_lpAtomicEquiv_rpow_eq_tsum hptop f]

/-- Explicit $L^\infty$ norm formula ($p = \infty$) on the weighted sequence product:
$\|(y, z)\|_\infty = \max(\|y\|_\infty, \|z\|_\infty)$. -/
theorem norm_lp_prod_top_eq_max
    (y : Lp ℝ ⊤ G.rightWeightMeasure) (z : Lp ℝ ⊤ G.leftWeightMeasure) :
    ‖WithLp.toLp ⊤ (y, z)‖ = max ‖y‖ ‖z‖ :=
  WithLp.prod_norm_eq_sup _

/-- Explicit $L^\infty$ norm formula ($p = \infty$) for `G.lpAtomicEquiv ⊤ f`. -/
theorem norm_lpAtomicEquiv_top (f : Lp ℝ ⊤ G.betaMeasure) :
    ‖G.lpAtomicEquiv ⊤ f‖ = max ‖G.rightRestrictLp ⊤ f‖ ‖G.leftRestrictLp ⊤ f‖ :=
  WithLp.prod_norm_eq_sup _

theorem memLp_update_s₀ {f : ℝ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p G.betaMeasure) (c : ℝ) :
    MemLp (Function.update f G.s₀ c) p G.betaMeasure := by
  refine hf.ae_eq ?_
  rw [EventuallyEq, ae_iff]
  have hsub : {x | ¬f x = Function.update f G.s₀ c x} ⊆ {G.s₀} := by
    intro x hx
    by_contra hne
    exact hx (Function.update_of_ne hne c f).symm
  exact measure_mono_null hsub G.betaMeasure_singleton_s₀

theorem toLp_update_s₀ (p : ℝ≥0∞) {f : ℝ → ℝ} (hf : MemLp f p G.betaMeasure) (c : ℝ) :
    (G.memLp_update_s₀ hf c).toLp (Function.update f G.s₀ c) = hf.toLp f := by
  apply MemLp.toLp_congr
  rw [EventuallyEq, ae_iff]
  have hsub : {x | ¬Function.update f G.s₀ c x = f x} ⊆ {G.s₀} := by
    intro x hx
    by_contra hne
    exact hx (Function.update_of_ne hne c f)
  exact measure_mono_null hsub G.betaMeasure_singleton_s₀

/-- Modifying the value assigned to $f$ at the fixed point $s_0$ does not change its image under
`G.lpAtomicEquiv p`, because $\mu_\beta(\{s_0\}) = 0$. -/
theorem lpAtomicEquiv_toLp_update_s₀ (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℝ}
    (hf : MemLp f p G.betaMeasure) (c : ℝ) :
    G.lpAtomicEquiv p ((G.memLp_update_s₀ hf c).toLp (Function.update f G.s₀ c)) =
      G.lpAtomicEquiv p (hf.toLp f) := by
  rw [G.toLp_update_s₀ p hf c]

theorem rightActiveIdx_eq_univ_of_lt (h : G.s₀ < G.b) : G.rightActiveIdx = Set.univ := by
  ext k
  simp [G.rightWeight_pos_iff k, h]

theorem leftActiveIdx_eq_univ_of_lt (h : G.a < G.s₀) : G.leftActiveIdx = Set.univ := by
  ext k
  simp [G.leftWeight_pos_iff k, h]

theorem rightActiveIdx_eq_empty_of_eq (h : G.s₀ = G.b) : G.rightActiveIdx = ∅ := by
  ext k
  simp [G.rightWeight_pos_iff k, h]

theorem leftActiveIdx_eq_empty_of_eq (h : G.a = G.s₀) : G.leftActiveIdx = ∅ := by
  ext k
  simp [G.leftWeight_pos_iff k, h]

/-- Orbit evaluation map $f \mapsto ((f(\beta^k(b)))_{k \in \mathbb{N}},
(f(\beta^k(a)))_{k \in \mathbb{N}})$ on full $\mathbb{N}$-indexed sequence spaces. -/
def orbitEval (f : ℝ → ℝ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun k ↦ f (G.rightNode k), fun k ↦ f (G.leftNode k))

private theorem jackson_left_endpoint_indicator_zero :
    ({0} : Set ℝ).indicator (1 : ℝ → ℝ) 0 = 1 := by
  simp

private theorem jackson_left_endpoint_indicator_ne_zero :
    ({0} : Set ℝ).indicator (1 : ℝ → ℝ) ≠ 0 := by
  intro h0
  have := congrFun h0 0
  simp at this

theorem jackson_left_endpoint_rightActiveIdx {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) :
    (jackson q 0 b hq0 hq1 hb0 (le_refl 0) hb0.le).rightActiveIdx = Set.univ :=
  rightActiveIdx_eq_univ_of_lt _ hb0

theorem jackson_left_endpoint_leftActiveIdx {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) :
    (jackson q 0 b hq0 hq1 hb0 (le_refl 0) hb0.le).leftActiveIdx = ∅ :=
  leftActiveIdx_eq_empty_of_eq _ rfl

/-- Remark `rem:Cardoso-Lp-reduction` (first part): for the Jackson grid on $[0, b]$ with $b > 0$
and $h = \mathbf{1}_{\{0\}}$, one has $h(0) = 1 \ne 0$, whereas $\int_0^b |h(x)|^p\,d_q x = 0$
for every $p \ne 0$ (in particular for all $1 \le p < \infty$). -/
theorem jackson_left_endpoint_integral_abs_rpow_indicator {q b p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hb0 : 0 < b) (hp : p ≠ 0) :
    ∫ x, |({0} : Set ℝ).indicator (1 : ℝ → ℝ) x| ^ p
      ∂(jackson q 0 b hq0 hq1 hb0 (le_refl 0) hb0.le).betaMeasure = 0 := by
  set G := jackson q 0 b hq0 hq1 hb0 (le_refl 0) hb0.le
  have hs₀ : G.s₀ = 0 := rfl
  have hae : (fun x ↦ |({0} : Set ℝ).indicator (1 : ℝ → ℝ) x| ^ p) =ᵐ[G.betaMeasure] 0 := by
    rw [EventuallyEq, ae_iff]
    have hsub : {x | ¬|({0} : Set ℝ).indicator (1 : ℝ → ℝ) x| ^ p = 0} ⊆ {G.s₀} := by
      intro x hx
      by_contra hne
      have hx0 : x ≠ 0 := by rwa [hs₀] at hne
      simp [hx0, Real.zero_rpow hp] at hx
    exact measure_mono_null hsub G.betaMeasure_singleton_s₀
  rw [integral_congr_ae hae]
  simp

/-- Remark `rem:Cardoso-Lp-reduction` ($L^p$ seminorm vanishing): for the Jackson grid on $[0, b]$
with $b > 0$ and $h = \mathbf{1}_{\{0\}}$, $\|h\|_{L^p(\mu_\beta)} = 0$ for every $p \ne 0$. -/
theorem jackson_left_endpoint_eLpNorm_indicator {q b : ℝ} {p : ℝ≥0∞}
    (hq0 : 0 < q) (hq1 : q < 1) (hb0 : 0 < b) (hp : p ≠ 0) :
    eLpNorm (({0} : Set ℝ).indicator (1 : ℝ → ℝ)) p
      (jackson q 0 b hq0 hq1 hb0 (le_refl 0) hb0.le).betaMeasure = 0 := by
  set G := jackson q 0 b hq0 hq1 hb0 (le_refl 0) hb0.le
  have hs₀ : G.s₀ = 0 := rfl
  rw [eLpNorm_eq_zero_iff hp, EventuallyEq, ae_iff]
  have hsub : {x | ¬({0} : Set ℝ).indicator (1 : ℝ → ℝ) x = 0} ⊆ {G.s₀} := by
    intro x hx
    by_contra hne
    have hx0 : x ≠ 0 := by rwa [hs₀] at hne
    simp [hx0] at hx
  exact measure_mono_null hsub G.betaMeasure_singleton_s₀

/-- Remark `rem:Cardoso-Lp-reduction` (second part): at the endpoint $a = 0 < b$, the left-orbit
evaluation sequence $(f(a q^k))_{k \in \mathbb{N}}$ is constantly $(f(0), f(0), \ldots)$. -/
theorem jackson_left_endpoint_orbitEval_snd {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (f : ℝ → ℝ) :
    ((jackson q 0 b hq0 hq1 hb0 (le_refl 0) hb0.le).orbitEval f).2 = fun _ : ℕ ↦ f 0 := by
  ext k
  simp [orbitEval]

/-- Consequently, the two-factor $\mathbb{N}$-indexed orbit evaluation map at $a = 0 < b$ is not
surjective onto $(\mathbb{N} \to \mathbb{R}) \times (\mathbb{N} \to \mathbb{R})$ (nor onto any
two-factor sequence space containing non-constant sequences). -/
theorem jackson_left_endpoint_orbitEval_not_surjective {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) :
    ¬ Function.Surjective (jackson q 0 b hq0 hq1 hb0 (le_refl 0) hb0.le).orbitEval := by
  intro hsurj
  obtain ⟨f, hf⟩ := hsurj (0, fun k : ℕ ↦ (k : ℝ))
  have hsnd := congrArg Prod.snd hf
  rw [jackson_left_endpoint_orbitEval_snd] at hsnd
  have h01 := congrFun hsnd 0
  have h11 := congrFun hsnd 1
  simp at h01 h11
  linarith

/-- In the weighted sequence space $\ell_q^p \times \ell_q^p$ (modeled via the geometric weight
measure on $I_b = \mathbb{N}$), the naive two-factor orbit restriction map at $a = 0 < b$ is not
surjective for any $p \in [0, \infty]$. -/
theorem jackson_left_endpoint_lp_orbitEval_not_surjective {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (p : ℝ≥0∞) :
    let G := jackson q 0 b hq0 hq1 hb0 (le_refl 0) hb0.le
    ¬ Function.Surjective fun f : ℝ → ℝ ↦
      (fun k : G.rightActiveIdx ↦ f (G.rightNode k.1),
       (by simpa [G] using memLp_const (f 0) :
         MemLp (fun k : G.rightActiveIdx ↦ f (G.leftNode k.1)) p G.rightWeightMeasure).toLp
         fun k : G.rightActiveIdx ↦ f (G.leftNode k.1)) := by
  intro G hsurj
  have h0mem : 0 ∈ G.rightActiveIdx := by
    rw [jackson_left_endpoint_rightActiveIdx hq0 hq1 hb0]; trivial
  have h1mem : 1 ∈ G.rightActiveIdx := by
    rw [jackson_left_endpoint_rightActiveIdx hq0 hq1 hb0]; trivial
  let k₀ : G.rightActiveIdx := ⟨0, h0mem⟩
  let k₁ : G.rightActiveIdx := ⟨1, h1mem⟩
  have hk01 : k₀ ≠ k₁ := fun h ↦ Nat.zero_ne_one (congrArg Subtype.val h)
  let u : G.rightActiveIdx → ℝ := fun k ↦ if k = k₀ then 1 else 0
  have hu_le : ∀ k : G.rightActiveIdx, ‖u k‖ ≤ ‖(1 : ℝ)‖ := by
    intro k; dsimp [u]; split_ifs <;> simp
  have hu_mem : MemLp u p G.rightWeightMeasure :=
    (memLp_const (1 : ℝ)).of_le (StronglyMeasurable.aestronglyMeasurable
      StronglyMeasurable.of_discrete) (.of_forall hu_le)
  obtain ⟨f, hf⟩ := hsurj (0, hu_mem.toLp u)
  have hsnd :
      (by simpa [G] using memLp_const (f 0) :
        MemLp (fun k : G.rightActiveIdx ↦ f (G.leftNode k.1)) p G.rightWeightMeasure).toLp
        (fun k : G.rightActiveIdx ↦ f (G.leftNode k.1)) = hu_mem.toLp u :=
    congrArg Prod.snd hf
  have hae : (fun k : G.rightActiveIdx ↦ f (G.leftNode k.1)) =ᵐ[G.rightWeightMeasure] u :=
    (MemLp.toLp_eq_toLp_iff _ _).mp hsnd
  have heq := G.eq_of_ae_eq_rightWeightMeasure hae
  have h0 := congrFun heq k₀
  have h1 := congrFun heq k₁
  have hl0 : f (G.leftNode k₀.1) = f 0 := by simp [G]
  have hl1 : f (G.leftNode k₁.1) = f 0 := by simp [G]
  rw [hl0] at h0
  rw [hl1] at h1
  dsimp [u] at h0 h1
  simp [hk01.symm] at h0 h1
  linarith

end BetaGrid

end Papers.arxiv_2607_06439
