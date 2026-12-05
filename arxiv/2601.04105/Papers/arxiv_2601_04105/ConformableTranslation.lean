module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Khoulane, Aziz El Ghazouani,
   M'hamed El Omari, "Time Reparametrization and Chaotic Dynamics in Conformable
   $C_0$-Semigroups", arXiv:2601.04105, https://arxiv.org/abs/2601.04105. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04105.ConformableLebesgue
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Similarity
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Conformable Translation Semigroup and Conjugacy on $L^{p,\alpha}(\mathbb{R}_+)$

Formalizes Section 6.1 of Khoulane, El Ghazouani, and El Omari (`arXiv:2601.04105`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
the classical left-translation $C_0$-semigroup $\{\tau(t)\}_{t \ge 0}$ on $L^p(0, \infty)$,
the conformable $\alpha$-translation semigroup
$(\mathcal{T}_\alpha(t) f)(x) = f((x^\alpha + t)^{1/\alpha})$ on $L^{p,\alpha}(\mathbb{R}_+)$
constructed via conjugation by $U_p$, its semigroup law, contraction bound, strong continuity,
and conjugacy identity $U_p \mathcal{T}_\alpha(t) U_p^{-1} = \tau(t)$.

## Main declarations

* `LpHalfLine`, `classicalLeftTranslationOp`, `classicalLeftTranslationOp_ae_eq`,
  `classicalLeftTranslation`, `classicalLeftTranslation_isComplexLinear`:
  classical left-translation $C_0$-semigroup $(\tau(t)g)(\xi) = g(\xi + t)$ on $L^p(0, \infty)$.
* `conformableTranslationOp`, `conformableTranslationOp_ae_eq`,
  `conformableTranslationSemigroup`, `conformableTranslationSemigroup_isComplexLinear`:
  conformable translation semigroup $(\mathcal{T}_\alpha(t)f)(x) = f((x^\alpha + t)^{1/\alpha})$,
  contraction bound $\|\mathcal{T}_\alpha(t) f\|_{p,\alpha} \le \|f\|_{p,\alpha}$, and strong
  continuity.
* `conformableLpIsometry_conj_conformableTranslation`,
  `conformableTranslationSemigroup_eq_similar`:
  intertwining identity $U_p \mathcal{T}_\alpha(t) U_p^{-1} = \tau(t)$.

## Source correspondence

* `Confshyon.tex` (`arXiv:2601.04105`):
  * Section 6.1 (Remark 6, L1110–1122): `LpHalfLine`,
    `classicalLeftTranslationOp`, `classicalLeftTranslation`,
    `conformableLpIsometry_conj_conformableTranslation`.
  * Section 6.1 (Definition 6, L1044–1055): `conformableTranslationOp`,
    `conformableTranslationOp_ae_eq`.
  * Section 6.1 (Proposition 10, L1057–1108):
    `conformableTranslationOp_zero`, `conformableTranslationOp_add`,
    `norm_conformableTranslationOp_le`, `conformableTranslationOp_continuousAt_zero`,
    `conformableTranslationSemigroup`.

## Formalization notes

* `Confshyon.tex:1057-1066` (Proposition 10): the left conformable shift
  $(\mathcal{T}_\alpha(t) f)(x) = f((x^\alpha + t)^{1/\alpha})$ satisfies the contraction bound
  $\|\mathcal{T}_\alpha(t) f\|_{p,\alpha} \le \|f\|_{p,\alpha}$ rather than strict equality
  $\|\mathcal{T}_\alpha(t) f\|_{p,\alpha} = \|f\|_{p,\alpha}$ for $t > 0$, and forms a classical
  $C_0$-semigroup rather than a $C_0$-$\alpha$-semigroup for $\alpha \in (0, 1)$. See
  `Papers.arxiv_2601_04105.ErrataCounterexamples`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_04105

/-! ### 1. Classical Left-Translation $C_0$-Semigroup on $L^p(0, \infty)$ -/

section ClassicalHalfLineTranslation

/-- The classical Lebesgue space $L^p(0, \infty; \mathbb{C})$. -/
abbrev LpHalfLine (p : ℝ≥0∞) :=
  MeasureTheory.Lp ℂ p (volume.restrict (Set.Ioi (0 : ℝ)))

/-- Extension by zero of an $L^p(0, \infty; \mathbb{C})$ function to $\mathbb{R}$. -/
@[expose] def extZeroHalfLine {p : ℝ≥0∞} (g : LpHalfLine p) : ℝ → ℂ :=
  (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ)

/-- Definitional unfolding for `extZeroHalfLine`. -/
theorem extZeroHalfLine_def {p : ℝ≥0∞} (g : LpHalfLine p) :
    extZeroHalfLine g = (Set.Ioi (0 : ℝ)).indicator (g : ℝ → ℂ) := rfl

/-- On $(0, \infty)$, `extZeroHalfLine g` agrees with `g`. -/
@[simp]
theorem extZeroHalfLine_of_pos {p : ℝ≥0∞} (g : LpHalfLine p) {ξ : ℝ} (hξ : 0 < ξ) :
    extZeroHalfLine g ξ = g ξ :=
  Set.indicator_of_mem hξ _

/-- On $(-\infty, 0]$, `extZeroHalfLine g` vanishes. -/
@[simp]
theorem extZeroHalfLine_of_nonpos {p : ℝ≥0∞} (g : LpHalfLine p) {ξ : ℝ} (hξ : ξ ≤ 0) :
    extZeroHalfLine g ξ = 0 :=
  Set.indicator_of_notMem (not_lt.mpr hξ) _

/-- Extension by zero of $g \in L^p(0, \infty)$ belongs to $L^p(\mathbb{R})$. -/
theorem memLp_extZeroHalfLine {p : ℝ≥0∞} (g : LpHalfLine p) :
    MemLp (extZeroHalfLine g) p volume := by
  rw [MemLp, extZeroHalfLine,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet]
  exact Lp.eLpNorm_lt_top g

/-- Extension by zero of $g \in L^p(0, \infty)$ is a.e. strongly measurable on $\mathbb{R}$. -/
theorem aestronglyMeasurable_extZeroHalfLine {p : ℝ≥0∞} (g : LpHalfLine p) :
    AEStronglyMeasurable (extZeroHalfLine g) volume :=
  (memLp_extZeroHalfLine g).aestronglyMeasurable

private lemma eLpNorm_extZeroHalfLine {p : ℝ≥0∞} (g : LpHalfLine p) :
    eLpNorm (extZeroHalfLine g) p volume = eLpNorm g p (volume.restrict (Set.Ioi 0)) :=
  eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet

private lemma memLp_shift_halfLine {p : ℝ≥0∞} (g : LpHalfLine p) (t : ℝ≥0) :
    MemLp (fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ))) p (volume.restrict (Set.Ioi 0)) :=
  ((memLp_extZeroHalfLine g).comp_measurePreserving
    (measurePreserving_add_right volume (t : ℝ))).mono_measure Measure.restrict_le_self

private lemma shift_halfLine_ae_eq {p : ℝ≥0∞} (g : LpHalfLine p) (t : ℝ≥0) :
    (fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ))) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun ξ : ℝ ↦ g (ξ + (t : ℝ)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
  exact Set.indicator_of_mem (add_pos_of_pos_of_nonneg hξ t.2) _

private lemma eLpNorm_shift_halfLine_le {p : ℝ≥0∞} (g : LpHalfLine p) (t : ℝ≥0) :
    eLpNorm (fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ))) p (volume.restrict (Set.Ioi 0)) ≤
      eLpNorm g p (volume.restrict (Set.Ioi 0)) := by
  calc eLpNorm (fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ))) p (volume.restrict (Set.Ioi 0))
      ≤ eLpNorm (fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ))) p volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm (extZeroHalfLine g) p volume :=
        eLpNorm_comp_measurePreserving (memLp_extZeroHalfLine g).aestronglyMeasurable
          (measurePreserving_add_right volume (t : ℝ))
    _ = eLpNorm g p (volume.restrict (Set.Ioi 0)) := eLpNorm_extZeroHalfLine g

private lemma extZeroHalfLine_add {p : ℝ≥0∞} (g₁ g₂ : LpHalfLine p) :
    extZeroHalfLine (g₁ + g₂) =ᵐ[volume]
      fun ξ : ℝ ↦ extZeroHalfLine g₁ ξ + extZeroHalfLine g₂ ξ := by
  have hadd := (ae_restrict_iff' measurableSet_Ioi).mp (Lp.coeFn_add g₁ g₂)
  filter_upwards [hadd] with ξ hξ
  by_cases hξ0 : ξ ∈ Set.Ioi (0 : ℝ)
  · have h1 := hξ hξ0
    simp only [Pi.add_apply] at h1
    dsimp only [extZeroHalfLine]
    rw [Set.indicator_of_mem hξ0, Set.indicator_of_mem hξ0, Set.indicator_of_mem hξ0, h1]
  · dsimp only [extZeroHalfLine]
    rw [Set.indicator_of_notMem hξ0, Set.indicator_of_notMem hξ0, Set.indicator_of_notMem hξ0,
      add_zero]

private lemma extZeroHalfLine_smul {p : ℝ≥0∞} (c : ℂ) (g : LpHalfLine p) :
    extZeroHalfLine (c • g) =ᵐ[volume] fun ξ : ℝ ↦ c • extZeroHalfLine g ξ := by
  have hsm := (ae_restrict_iff' measurableSet_Ioi).mp (Lp.coeFn_smul c g)
  filter_upwards [hsm] with ξ hξ
  by_cases hξ0 : ξ ∈ Set.Ioi (0 : ℝ)
  · have h1 := hξ hξ0
    simp only [Pi.smul_apply] at h1
    dsimp only [extZeroHalfLine]
    rw [Set.indicator_of_mem hξ0, Set.indicator_of_mem hξ0, h1]
  · dsimp only [extZeroHalfLine]
    rw [Set.indicator_of_notMem hξ0, Set.indicator_of_notMem hξ0, smul_zero]

/-- **Classical left-translation operator (Remark 6, L1111–1114)**:
for $1 \le p < \infty$ and $t \ge 0$, $(\tau(t)g)(\xi) = g(\xi + t)$ as a bounded
$\mathbb{C}$-linear operator on $L^p(0, \infty)$. -/
def classicalLeftTranslationOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (_hp : p ≠ ⊤) (t : ℝ≥0) :
    LpHalfLine p →L[ℂ] LpHalfLine p :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_shift_halfLine g t).toLp _
      map_add' := fun g₁ g₂ ↦ by
        refine Lp.ext ?_
        have h1 := (memLp_shift_halfLine (g₁ + g₂) t).coeFn_toLp
        have h2 := Lp.coeFn_add ((memLp_shift_halfLine g₁ t).toLp _)
          ((memLp_shift_halfLine g₂ t).toLp _)
        have h3 := (memLp_shift_halfLine g₁ t).coeFn_toLp
        have h4 := (memLp_shift_halfLine g₂ t).coeFn_toLp
        have htr := ((measurePreserving_add_right volume (t : ℝ)).quasiMeasurePreserving.ae_eq_comp
          (extZeroHalfLine_add g₁ g₂)).filter_mono (ae_restrict_le (s := Set.Ioi (0 : ℝ)))
        filter_upwards [h1, h2, h3, h4, htr] with ξ hx1 hx2 hx3 hx4 hxtr
        dsimp only [Function.comp_apply] at hxtr
        rw [hx1, hxtr, hx2, Pi.add_apply, hx3, hx4]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply]
        refine Lp.ext ?_
        have h1 := (memLp_shift_halfLine (c • g) t).coeFn_toLp
        have h2 := Lp.coeFn_smul c ((memLp_shift_halfLine g t).toLp _)
        have h3 := (memLp_shift_halfLine g t).coeFn_toLp
        have htr := ((measurePreserving_add_right volume (t : ℝ)).quasiMeasurePreserving.ae_eq_comp
          (extZeroHalfLine_smul c g)).filter_mono (ae_restrict_le (s := Set.Ioi (0 : ℝ)))
        filter_upwards [h1, h2, h3, htr] with ξ hx1 hx2 hx3 hxtr
        dsimp only [Function.comp_apply] at hxtr
        rw [hx1, hxtr, hx2, Pi.smul_apply, hx3] }
    1 fun g ↦ by
      change ‖(memLp_shift_halfLine g t).toLp _‖ ≤ 1 * ‖g‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_shift_halfLine g t).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_shift_halfLine_le g t)

private lemma classicalLeftTranslationOp_coeFn_ae_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (t : ℝ≥0) (g : LpHalfLine p) :
    (classicalLeftTranslationOp p hp t g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ)) :=
  (memLp_shift_halfLine g t).coeFn_toLp

/-- Almost-everywhere evaluation $(\tau(t)g)(\xi) = g(\xi + t)$ on $(0, \infty)$. -/
theorem classicalLeftTranslationOp_ae_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (t : ℝ≥0)
    (g : LpHalfLine p) :
    classicalLeftTranslationOp p hp t g =ᵐ[volume.restrict (Set.Ioi 0)]
      fun ξ : ℝ ↦ g (ξ + (t : ℝ)) :=
  (classicalLeftTranslationOp_coeFn_ae_eq p hp t g).trans (shift_halfLine_ae_eq g t)

/-- Identity property $\tau(0) = \mathrm{Id}$ on $L^p(0, \infty)$. -/
@[simp]
theorem classicalLeftTranslationOp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    classicalLeftTranslationOp p hp 0 = ContinuousLinearMap.id ℂ (LpHalfLine p) := by
  ext g : 1
  refine Lp.ext ?_
  filter_upwards [classicalLeftTranslationOp_ae_eq p hp 0 g] with ξ hξ
  simpa using hξ

/-- Semigroup law $\tau(s + t) = \tau(s) \circ \tau(t)$ on $L^p(0, \infty)$. -/
theorem classicalLeftTranslationOp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (s t : ℝ≥0) :
    classicalLeftTranslationOp p hp (s + t) =
      (classicalLeftTranslationOp p hp s).comp (classicalLeftTranslationOp p hp t) := by
  ext g : 1
  refine Lp.ext ?_
  have h1 := classicalLeftTranslationOp_ae_eq p hp (s + t) g
  have h2 := classicalLeftTranslationOp_ae_eq p hp s (classicalLeftTranslationOp p hp t g)
  have h3 := (ae_restrict_iff' measurableSet_Ioi).mp (classicalLeftTranslationOp_ae_eq p hp t g)
  have h3_ind : extZeroHalfLine (classicalLeftTranslationOp p hp t g) =ᵐ[volume]
      (Set.Ioi (0 : ℝ)).indicator (fun η : ℝ ↦ g (η + (t : ℝ))) := by
    filter_upwards [h3] with η hη
    by_cases hη0 : η ∈ Set.Ioi (0 : ℝ)
    · dsimp only [extZeroHalfLine]
      rw [Set.indicator_of_mem hη0, Set.indicator_of_mem hη0, hη hη0]
    · dsimp only [extZeroHalfLine]
      rw [Set.indicator_of_notMem hη0, Set.indicator_of_notMem hη0]
  have htr := ((measurePreserving_add_right volume (s : ℝ)).quasiMeasurePreserving.ae_eq_comp
    h3_ind).filter_mono (ae_restrict_le (s := Set.Ioi (0 : ℝ)))
  filter_upwards [h1, h2, htr, ae_restrict_mem measurableSet_Ioi] with ξ hx1 hx2 hxtr (hξ : 0 < ξ)
  have hξs : ξ + (s : ℝ) ∈ Set.Ioi (0 : ℝ) := add_pos_of_pos_of_nonneg hξ s.2
  dsimp only [Function.comp_apply] at hxtr
  rw [extZeroHalfLine, Set.indicator_of_mem hξs, Set.indicator_of_mem hξs] at hxtr
  rw [hx1, ContinuousLinearMap.comp_apply, hx2, hxtr, NNReal.coe_add, add_assoc]

/-- Contraction bound $\|\tau(t)g\|_{L^p(0, \infty)} \le \|g\|_{L^p(0, \infty)}$ for $t \ge 0$. -/
theorem norm_classicalLeftTranslationOp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (t : ℝ≥0)
    (g : LpHalfLine p) :
    ‖classicalLeftTranslationOp p hp t g‖ ≤ ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (classicalLeftTranslationOp_coeFn_ae_eq p hp t g)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_shift_halfLine_le g t)

/-- Strong continuity at $t = 0$ of the classical left-translation semigroup on $L^p(0, \infty)$
for $1 \le p < \infty$. -/
theorem classicalLeftTranslationOp_continuousAt_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : LpHalfLine p) :
    ContinuousAt (fun t : ℝ≥0 ↦ classicalLeftTranslationOp p hp t g) 0 := by
  rw [ContinuousAt, classicalLeftTranslationOp_zero, ContinuousLinearMap.id_apply,
    tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ t : ℝ≥0,
      ‖classicalLeftTranslationOp p hp t g - g‖ ≤
        ENNReal.toReal (eLpNorm (fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ)) -
          (extZeroHalfLine g) ξ) p volume) := by
    intro t
    have hae : (↑(classicalLeftTranslationOp p hp t g - g) : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioi 0)]
        fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ)) - (extZeroHalfLine g) ξ := by
      have hsub := Lp.coeFn_sub (classicalLeftTranslationOp p hp t g) g
      have h1 := classicalLeftTranslationOp_coeFn_ae_eq p hp t g
      filter_upwards [hsub, h1, ae_restrict_mem measurableSet_Ioi] with ξ hξ hξ1 (hξ0 : 0 < ξ)
      rw [hξ, Pi.sub_apply, hξ1,
        show extZeroHalfLine g ξ = g ξ from Set.indicator_of_mem hξ0 _]
    have hmem_diff : MemLp (fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ)) -
        (extZeroHalfLine g) ξ) p volume :=
      ((memLp_extZeroHalfLine g).comp_measurePreserving
        (measurePreserving_add_right volume (t : ℝ))).sub (memLp_extZeroHalfLine g)
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    exact ENNReal.toReal_mono hmem_diff.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have htend_e : Filter.Tendsto (fun t : ℝ≥0 ↦
      eLpNorm (fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ)) - (extZeroHalfLine g) ξ) p volume)
      (nhds 0) (nhds 0) :=
    (MemLp.tendsto_eLpNorm_comp_add_sub (memLp_extZeroHalfLine g) Fact.out hp).comp
      NNReal.continuous_coe.continuousAt
  have htend_r : Filter.Tendsto (fun t : ℝ≥0 ↦
      ENNReal.toReal (eLpNorm (fun ξ : ℝ ↦ (extZeroHalfLine g) (ξ + (t : ℝ)) -
        (extZeroHalfLine g) ξ) p volume))
      (nhds 0) (nhds 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_e
  exact squeeze_zero (fun t ↦ norm_nonneg _) hbound htend_r

/-- The classical left-translation $C_0$-semigroup $\{\tau(t)\}_{t \ge 0}$ on $L^p(0, \infty)$
(`TauCeti.Semigroups.StronglyContinuousSemigroup`). -/
@[expose] def classicalLeftTranslation (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (LpHalfLine p) where
  toFun t := (classicalLeftTranslationOp p hp t).restrictScalars ℝ
  map_zero' := by
    ext g : 1
    exact congrArg (fun T ↦ T g) (classicalLeftTranslationOp_zero p hp)
  map_add' s t := by
    ext g : 1
    exact congrArg (fun T ↦ T g) (classicalLeftTranslationOp_add p hp s t)
  continuousAt_zero' g := classicalLeftTranslationOp_continuousAt_zero p hp g

/-- Pointwise evaluation of `classicalLeftTranslation`. -/
@[simp]
theorem classicalLeftTranslation_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (t : ℝ≥0)
    (g : LpHalfLine p) :
    classicalLeftTranslation p hp t g = classicalLeftTranslationOp p hp t g := rfl

/-- The classical left-translation semigroup is $\mathbb{C}$-linear. -/
theorem classicalLeftTranslation_isComplexLinear (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    (classicalLeftTranslation p hp).IsComplexLinear :=
  (classicalLeftTranslation p hp).isComplexLinear_iff.mpr fun t z g ↦
    (classicalLeftTranslationOp p hp t).map_smul z g

end ClassicalHalfLineTranslation

/-! ### 2. Conformable $\alpha$-Translation Semigroup (Definition 6) -/

section ConformableTranslationDef

/-- **Conformable $\alpha$-translation operator (Definition 6, L1044–1055)**:
for $\alpha > 0$, $1 \le p < \infty$, and $t \ge 0$,
$\mathcal{T}_\alpha(t) = U_p^{-1} \tau(t) U_p \in \mathcal{L}(L^{p,\alpha}(\mathbb{R}_+))$. -/
@[expose] def conformableTranslationOp {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (t : ℝ≥0) :
    ConformableLp ℂ p α (Set.Ioi 0) →L[ℂ] ConformableLp ℂ p α (Set.Ioi 0) :=
  let U := conformableLpIsometry hα p hp
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((classicalLeftTranslationOp p hp t).comp U.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Pointwise evaluation of `conformableTranslationOp`. -/
@[simp]
theorem conformableTranslationOp_apply {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (t : ℝ≥0) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    conformableTranslationOp hα p hp t f =
      (conformableLpIsometry hα p hp).symm
        (classicalLeftTranslationOp p hp t (conformableLpIsometry hα p hp f)) := rfl

private lemma smul_measure_ac (c : ℝ≥0∞) (μ : Measure ℝ) : (c • μ) ≪ μ :=
  Measure.AbsolutelyContinuous.mk fun _ _ hs0 ↦ by simp [hs0]

/-- Quasi-measure-preservation of $x \mapsto x^\alpha$ from $(0, \infty, d^\alpha x)$ to
$(0, \infty, dx)$. -/
theorem quasiMeasurePreserving_rpow_Ioi {α : ℝ} (hα : 0 < α) :
    QuasiMeasurePreserving (fun x : ℝ ↦ x ^ α)
      (conformableMeasure α (Set.Ioi 0)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ x ^ α) (conformableMeasure α (Set.Ioi 0))
      ((ENNReal.ofReal α⁻¹) • volume.restrict (Set.Ioi (0 : ℝ))) :=
    ⟨measurable_id.pow_const α, map_rpow_conformableMeasure_Ioi hα⟩
  exact ⟨(measurable_id.pow_const α).aemeasurable,
    hmp.quasiMeasurePreserving.absolutelyContinuous.trans (smul_measure_ac _ _)⟩

/-- Quasi-measure-preservation of $\xi \mapsto \xi^{1/\alpha}$ from $(0, \infty, d\xi)$ to
$(0, \infty, d^\alpha x)$. -/
theorem quasiMeasurePreserving_rpow_inv_Ioi {α : ℝ} (hα : 0 < α) :
    QuasiMeasurePreserving (fun ξ : ℝ ↦ ξ ^ (1 / α))
      (volume.restrict (Set.Ioi (0 : ℝ))) (conformableMeasure α (Set.Ioi 0)) := by
  have hmp : MeasurePreserving (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict (Set.Ioi (0 : ℝ)))
      ((ENNReal.ofReal α) • conformableMeasure α (Set.Ioi 0)) :=
    ⟨measurable_id.pow_const (1 / α), map_rpow_inv_volume_Ioi hα⟩
  exact ⟨(measurable_id.pow_const (1 / α)).aemeasurable,
    hmp.quasiMeasurePreserving.absolutelyContinuous.trans (smul_measure_ac _ _)⟩

/-- Quasi-measure-preservation of $x \mapsto x^\alpha + t$ from $(0, \infty, d^\alpha x)$ to
$(0, \infty, d\xi)$ for $t \ge 0$. -/
theorem quasiMeasurePreserving_rpow_add_Ioi {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    QuasiMeasurePreserving (fun x : ℝ ↦ x ^ α + (t : ℝ))
      (conformableMeasure α (Set.Ioi 0)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hmeas : Measurable (fun x : ℝ ↦ x ^ α + (t : ℝ)) :=
    (measurable_id.pow_const α).add_const (t : ℝ)
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hcomp : Measure.map (fun x : ℝ ↦ x ^ α + (t : ℝ)) (conformableMeasure α (Set.Ioi 0)) =
      Measure.map ((fun ξ : ℝ ↦ ξ + (t : ℝ)) ∘ (fun x : ℝ ↦ x ^ α))
        (conformableMeasure α (Set.Ioi 0)) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun ξ : ℝ ↦ ξ + (t : ℝ))
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ α),
    map_rpow_conformableMeasure_Ioi hα]
  have hmap_add : Measure.map (fun ξ : ℝ ↦ ξ + (t : ℝ))
      ((ENNReal.ofReal α⁻¹) • volume.restrict (Set.Ioi (0 : ℝ))) =
      (ENNReal.ofReal α⁻¹) • Measure.map (fun ξ : ℝ ↦ ξ + (t : ℝ))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Measure.ext fun s hs ↦ ?_
    have hadd_m : Measurable fun ξ : ℝ ↦ ξ + (t : ℝ) := by fun_prop
    rw [Measure.map_apply hadd_m hs, smul_apply, smul_eq_mul,
      smul_apply, smul_eq_mul, Measure.map_apply hadd_m hs]
  rw [hmap_add]
  have hrest : Measure.map (fun ξ : ℝ ↦ ξ + (t : ℝ)) (volume.restrict (Set.Ioi (0 : ℝ))) ≤
      volume.restrict (Set.Ioi (0 : ℝ)) := by
    have hmp := (measurePreserving_add_right volume (t : ℝ)).restrict_preimage_emb
      (measurableEmbedding_addRight (t : ℝ)) (Set.Ioi (t : ℝ))
    have hpre : (fun ξ : ℝ ↦ ξ + (t : ℝ)) ⁻¹' Set.Ioi (t : ℝ) = Set.Ioi (0 : ℝ) := by
      ext ξ; simp
    rw [hpre] at hmp
    rw [hmp.map_eq]
    exact Measure.restrict_mono (Set.Ioi_subset_Ioi t.2) le_rfl
  exact (Measure.absolutelyContinuous_of_le (smul_mono_right _ hrest)).trans
    (smul_measure_ac _ _)

/-- **Pointwise a.e. formula (Definition 6, L1048–1050)**:
$(\mathcal{T}_\alpha(t) f)(x) = f((x^\alpha + t)^{1/\alpha})$ almost everywhere with respect to
$d^\alpha x = x^{\alpha - 1}\,dx$ on $(0, \infty)$. -/
theorem conformableTranslationOp_ae_eq {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (t : ℝ≥0) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    conformableTranslationOp hα p hp t f =ᵐ[conformableMeasure α (Set.Ioi 0)]
      fun x : ℝ ↦ f ((x ^ α + (t : ℝ)) ^ (1 / α)) := by
  let U := conformableLpIsometry hα p hp
  have h1 := conformableLpIsometry_symm_ae_eq hα p hp (classicalLeftTranslationOp p hp t (U f))
  have h2 := (quasiMeasurePreserving_rpow_Ioi hα).ae_eq_comp
    (classicalLeftTranslationOp_ae_eq p hp t (U f))
  have h3 := (quasiMeasurePreserving_rpow_add_Ioi hα t).ae_eq_comp
    (conformableLpIsometry_ae_eq hα p hp f)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2 hx3
  rw [conformableTranslationOp_apply, hx1, hx2, hx3, smul_smul, ← Real.rpow_add hα,
    add_neg_cancel, Real.rpow_zero, one_smul]

end ConformableTranslationDef

/-! ### 3. Semigroup Law, Contraction & Conjugacy (Proposition 10) -/

section ConformableTranslationSemigroup

/-- Identity property $\mathcal{T}_\alpha(0) = \mathrm{Id}$ (Proposition 10,
L1080). -/
@[simp]
theorem conformableTranslationOp_zero {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    conformableTranslationOp hα p hp 0 =
      ContinuousLinearMap.id ℂ (ConformableLp ℂ p α (Set.Ioi 0)) := by
  ext f : 1
  simp

/-- Semigroup law $\mathcal{T}_\alpha(s + t) = \mathcal{T}_\alpha(s) \circ \mathcal{T}_\alpha(t)$
(Proposition 10, L1070–1079). -/
theorem conformableTranslationOp_add {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (s t : ℝ≥0) :
    conformableTranslationOp hα p hp (s + t) =
      (conformableTranslationOp hα p hp s).comp (conformableTranslationOp hα p hp t) := by
  ext f : 1
  simp [classicalLeftTranslationOp_add]

/-- Contraction bound $\|\mathcal{T}_\alpha(t) f\|_{p,\alpha} \le \|f\|_{p,\alpha}$ for $t \ge 0$
(Proposition 10, L1092–1098). -/
theorem norm_conformableTranslationOp_le {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (t : ℝ≥0) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    ‖conformableTranslationOp hα p hp t f‖ ≤ ‖f‖ := by
  let U := conformableLpIsometry hα p hp
  calc ‖conformableTranslationOp hα p hp t f‖
      = ‖U.symm (classicalLeftTranslationOp p hp t (U f))‖ := by
        rw [conformableTranslationOp_apply]
    _ = ‖classicalLeftTranslationOp p hp t (U f)‖ := U.symm.norm_map _
    _ ≤ ‖U f‖ := norm_classicalLeftTranslationOp_le p hp t (U f)
    _ = ‖f‖ := U.norm_map f

/-- Strong continuity at $t = 0$ of $\{\mathcal{T}_\alpha(t)\}_{t \ge 0}$ on
$L^{p,\alpha}(\mathbb{R}_+)$ (Proposition 10, L1105–1108). -/
theorem conformableTranslationOp_continuousAt_zero {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    ContinuousAt (fun t : ℝ≥0 ↦ conformableTranslationOp hα p hp t f) 0 := by
  have heq : (fun t : ℝ≥0 ↦ conformableTranslationOp hα p hp t f) =
      (conformableLpIsometry hα p hp).symm ∘
        fun t : ℝ≥0 ↦ classicalLeftTranslationOp p hp t (conformableLpIsometry hα p hp f) :=
    funext fun t ↦ conformableTranslationOp_apply hα p hp t f
  rw [heq]
  exact (conformableLpIsometry hα p hp).symm.continuous.continuousAt.comp
    (classicalLeftTranslationOp_continuousAt_zero p hp (conformableLpIsometry hα p hp f))

/-- The conformable translation semigroup $\{\mathcal{T}_\alpha(t)\}_{t \ge 0}$ bundled as a
`TauCeti.Semigroups.StronglyContinuousSemigroup` on $L^{p,\alpha}(\mathbb{R}_+)$. -/
@[expose] def conformableTranslationSemigroup {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (ConformableLp ℂ p α (Set.Ioi 0)) where
  toFun t := (conformableTranslationOp hα p hp t).restrictScalars ℝ
  map_zero' := by
    ext f : 1
    exact congrArg (fun T ↦ T f) (conformableTranslationOp_zero hα p hp)
  map_add' s t := by
    ext f : 1
    exact congrArg (fun T ↦ T f) (conformableTranslationOp_add hα p hp s t)
  continuousAt_zero' f := conformableTranslationOp_continuousAt_zero hα p hp f

/-- Pointwise evaluation of `conformableTranslationSemigroup`. -/
@[simp]
theorem conformableTranslationSemigroup_apply {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (t : ℝ≥0) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    conformableTranslationSemigroup hα p hp t f = conformableTranslationOp hα p hp t f := rfl

/-- The conformable translation semigroup is $\mathbb{C}$-linear. -/
theorem conformableTranslationSemigroup_isComplexLinear {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    (conformableTranslationSemigroup hα p hp).IsComplexLinear :=
  (conformableTranslationSemigroup hα p hp).isComplexLinear_iff.mpr fun t z f ↦
    (conformableTranslationOp hα p hp t).map_smul z f

/-- Real-linear continuous equivalence induced by $U_p^{-1}$ from $L^p(0, \infty)$ to
$L^{p,\alpha}(\mathbb{R}_+)$. -/
@[expose] def conformableLpIsometrySymmRealEquiv {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    LpHalfLine p ≃L[ℝ] ConformableLp ℂ p α (Set.Ioi 0) where
  toFun g := (conformableLpIsometry hα p hp).symm g
  map_add' g₁ g₂ := (conformableLpIsometry hα p hp).symm.map_add g₁ g₂
  map_smul' c g := by
    rw [RingHom.id_apply, ← algebraMap_smul ℂ c g,
      (conformableLpIsometry hα p hp).symm.map_smul, algebraMap_smul]
  invFun f := conformableLpIsometry hα p hp f
  left_inv g := (conformableLpIsometry hα p hp).apply_symm_apply g
  right_inv f := (conformableLpIsometry hα p hp).symm_apply_apply f
  continuous_toFun := (conformableLpIsometry hα p hp).symm.continuous
  continuous_invFun := (conformableLpIsometry hα p hp).continuous

/-- Forward evaluation of `conformableLpIsometrySymmRealEquiv`. -/
@[simp]
theorem conformableLpIsometrySymmRealEquiv_apply {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (g : LpHalfLine p) :
    conformableLpIsometrySymmRealEquiv hα p hp g =
      (conformableLpIsometry hα p hp).symm g := rfl

/-- Inverse evaluation of `conformableLpIsometrySymmRealEquiv`. -/
@[simp]
theorem conformableLpIsometrySymmRealEquiv_symm_apply {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    (conformableLpIsometrySymmRealEquiv hα p hp).symm f =
      conformableLpIsometry hα p hp f := rfl

/-- **Conjugacy with classical left translation (Remark 6, L1117)**:
$\tau(t) = U_p \mathcal{T}_\alpha(t) U_p^{-1}$ on $L^p(0, \infty)$ for all $t \ge 0$. -/
theorem conformableLpIsometry_conj_conformableTranslation {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (t : ℝ≥0) (g : LpHalfLine p) :
    conformableLpIsometry hα p hp
        (conformableTranslationOp hα p hp t ((conformableLpIsometry hα p hp).symm g)) =
      classicalLeftTranslationOp p hp t g := by
  simp

/-- Semigroup-level similarity identity: `conformableTranslationSemigroup` is the conjugate of
`classicalLeftTranslation` along `conformableLpIsometrySymmRealEquiv`. -/
theorem conformableTranslationSemigroup_eq_similar {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    conformableTranslationSemigroup hα p hp =
      (classicalLeftTranslation p hp).similar
        (conformableLpIsometrySymmRealEquiv hα p hp) := by
  ext t f : 2
  simp [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_apply_apply]

end ConformableTranslationSemigroup

end Papers.arxiv_2601_04105
