module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui, Cheikh
   Saliou Ndiaye, Artem Zvavitch, "Volume and Projection Inequalities II: Determinants and
   $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2608_24081.DeterminantDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2608_24081.DeterminantLift

/-!
# Weak Three-Dimensional Determinant Algebra and Integral Representation

This module formalizes the strip-measure integral representation, the $3 \times 3$ binary and
$p$-power determinant inequalities (`lem:representation-p-01`, `lem:desired-ineq-12-01`,
`lem:desired-ineq-12`), and the self-contained weighted $\{0, 1\}$ $p = 1$ determinant inequality
from Section 3.3 of *Volume and Projection Inequalities II: Determinants and $L_p$-Sums*
(`arXiv:2608.24081`):

1. **Strip measure and integral representation (`stripIndicator`, `stripMeasure`,
   `rpow_abs_sub_eq_integral_stripMeasure`)**: for every $p \in (0, 1)$ and $a, b \in \mathbb{R}$,
   $|a - b|^p = \int |1_{[s, s+t]}(a) - 1_{[s, s+t]}(b)|\,d\mu_p(s, t)$ where
   $d\mu_p(s, t) = \frac{p(1-p)}{2}\,ds\,t^{p-2}\,dt$ on $\mathbb{R} \times (0, \infty)$.
2. **Binary $3 \times 3$ determinant identity (`triExcess`,
   `abs_det_finThree_ones_eq_sum_triExcess`)**: for $x, y \in \{0, 1\}^3$,
   $|\det(\mathbf{1}, x, y)| = \sum_{i \ne j} X_i Y_j$.
3. **Real $3 \times 3$ $p$-power inequality (`triExcessPow`,
   `abs_det_finThree_ones_rpow_le_sum_triExcess`,
   `abs_det_finThree_ones_rpow_le_integral_stripMeasure`)**: for $p \in (0, 1)$ and
   $a, b \in \mathbb{R}^3$,
   $|\det(\mathbf{1}, a, b)|^p \le \sum_{i \ne j} A_i B_j = \iint |\det(\mathbf{1},
   1_{[s, s+t]}(a), 1_{[\sigma, \sigma+\tau]}(b))|\,d\mu_p(s, t)\,d\mu_p(\sigma, \tau)$.
4. **Weighted $\{0, 1\}$ $p = 1$ inequality (`binary_weighted_det_ineq_one`)**: elementary
   four-bucket algebraic proof under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_24081.stripIndicator`, `Papers.arxiv_2608_24081.stripMeasure`
- `Papers.arxiv_2608_24081.integrable_abs_sub_stripIndicator`,
  `Papers.arxiv_2608_24081.rpow_abs_sub_eq_iterated_integral_strip`,
  `Papers.arxiv_2608_24081.rpow_abs_sub_eq_integral_stripMeasure`
- `Papers.arxiv_2608_24081.triExcess`,
  `Papers.arxiv_2608_24081.abs_det_finThree_ones_eq_sum_triExcess`
- `Papers.arxiv_2608_24081.triExcessPow`,
  `Papers.arxiv_2608_24081.abs_det_finThree_ones_rpow_le_sum_triExcess`,
  `Papers.arxiv_2608_24081.integrable_abs_det_finThree_ones_stripIndicator`,
  `Papers.arxiv_2608_24081.abs_det_finThree_ones_rpow_le_integral_stripMeasure`
- `Papers.arxiv_2608_24081.binary_weighted_det_ineq_one`

## Source correspondence

- Lemma `lem:representation-p-01` (L1454–1490): `rpow_abs_sub_eq_iterated_integral_strip`,
  `rpow_abs_sub_eq_integral_stripMeasure`.
- Lemma `lem:desired-ineq-12-01` (L1492–1543): `triExcess`,
  `abs_det_finThree_ones_eq_sum_triExcess`.
- Lemma `lem:desired-ineq-12` (L1545–1731): `triExcessPow`,
  `abs_det_finThree_ones_rpow_le_sum_triExcess`,
  `abs_det_finThree_ones_rpow_le_integral_stripMeasure`.
- Weighted $\{0, 1\}$ $p = 1$ minor inequality (L1785–1795): `binary_weighted_det_ineq_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2608_24081

section StripRepresentation

/-- Indicator function $1_{[s, s+t]}(a)$ on $\mathbb{R}$. -/
def stripIndicator (s t a : ℝ) : ℝ :=
  Set.indicator (Icc s (s + t)) (fun _ ↦ (1 : ℝ)) a

/-- Definitional unfolding of `stripIndicator`. -/
theorem stripIndicator_def (s t a : ℝ) :
    stripIndicator s t a = Set.indicator (Icc s (s + t)) (fun _ ↦ (1 : ℝ)) a := by rfl

/-- Pointwise conditional form of `stripIndicator`. -/
@[simp, grind =]
theorem stripIndicator_apply (s t a : ℝ) :
    stripIndicator s t a = if s ≤ a ∧ a ≤ s + t then 1 else 0 := by
  simp [stripIndicator_def, Set.indicator_apply, Set.mem_Icc]

/-- Nonnegativity of `stripIndicator`. -/
theorem stripIndicator_nonneg (s t a : ℝ) : 0 ≤ stripIndicator s t a := by
  rw [stripIndicator_apply]; split_ifs <;> norm_num

/-- Upper bound `stripIndicator s t a ≤ 1`. -/
theorem stripIndicator_le_one (s t a : ℝ) : stripIndicator s t a ≤ 1 := by
  rw [stripIndicator_apply]; split_ifs <;> norm_num

/-- Every value of `stripIndicator` is `0` or `1`. -/
theorem stripIndicator_zero_or_one (s t a : ℝ) :
    stripIndicator s t a = 0 ∨ stripIndicator s t a = 1 := by
  rw [stripIndicator_apply]; split_ifs <;> simp

private lemma stripIndicator_eq_indicator_left (s t a : ℝ) :
    stripIndicator s t a = (Icc (a - t) a).indicator (fun _ ↦ (1 : ℝ)) s := by
  rw [stripIndicator_apply, Set.indicator_apply]; congr 1
  exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩

private lemma measurable_abs_sub_stripIndicator (a b : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ |stripIndicator z.1 z.2 a - stripIndicator z.1 z.2 b|) := by
  have hm : ∀ x : ℝ, Measurable (fun z : ℝ × ℝ ↦ stripIndicator z.1 z.2 x) := fun x ↦ by
    have hset : MeasurableSet {z : ℝ × ℝ | z.1 ≤ x ∧ x ≤ z.1 + z.2} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
    have heq : (fun z : ℝ × ℝ ↦ stripIndicator z.1 z.2 x) =
        {z : ℝ × ℝ | z.1 ≤ x ∧ x ≤ z.1 + z.2}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext z; simp [stripIndicator_apply, Set.indicator_apply]
    rw [heq]; exact (measurable_const : Measurable (fun _ : ℝ × ℝ ↦ (1 : ℝ))).indicator hset
  exact continuous_abs.measurable.comp ((hm a).sub (hm b))

private lemma abs_sub_stripIndicator_lt (a b s t : ℝ) (htb : t < b - a) :
    |stripIndicator s t a - stripIndicator s t b| =
      (Icc (a - t) a).indicator (fun _ ↦ (1 : ℝ)) s +
        (Icc (b - t) b).indicator (fun _ ↦ (1 : ℝ)) s := by
  rw [stripIndicator_eq_indicator_left s t a, stripIndicator_eq_indicator_left s t b]
  by_cases h1 : s ∈ Icc (a - t) a <;> by_cases h2 : s ∈ Icc (b - t) b
  · exfalso; linarith [h1.2, h2.1]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma abs_sub_stripIndicator_ge (a b s t : ℝ) (hab : a < b) (htb : b - a ≤ t) :
    |stripIndicator s t a - stripIndicator s t b| =
      (Ico (a - t) (b - t)).indicator (fun _ ↦ (1 : ℝ)) s +
        (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) s := by
  rw [stripIndicator_eq_indicator_left s t a, stripIndicator_eq_indicator_left s t b]
  rcases lt_or_ge s (a - t) with h1 | h1
  · simp [Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc, not_le.mpr h1,
      show ¬(b - t ≤ s) by linarith, show ¬(a < s) by linarith]
  rcases lt_or_ge s (b - t) with h2 | h2
  · have hsa : s ≤ a := by linarith
    simp [Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc, h1, hsa, h2, not_le.mpr h2, not_lt.mpr hsa]
  rcases le_or_gt s a with h3 | h3
  · have hsb : s ≤ b := by linarith
    simp [Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc, h1, h2, h3, hsb, not_lt.mpr h2, not_lt.mpr h3]
  rcases le_or_gt s b with h4 | h4
  · have hbt : b - t ≤ s := by linarith
    simp [Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc, not_le.mpr h3, hbt, h4, h3, not_lt.mpr hbt]
  · simp [Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc,
      show ¬(s ≤ a) by linarith, not_le.mpr h4, show ¬(s < b - t) by linarith]

private lemma integrable_indicator_one {s : Set ℝ} (hs : MeasurableSet s) (hm : volume s < ∞) :
    Integrable (s.indicator fun _ ↦ (1 : ℝ)) :=
  (integrable_indicator_iff hs).mpr (integrableOn_const (C := (1 : ℝ)) hm.ne)

private lemma integral_indicator_one {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x : ℝ, s.indicator (fun _ ↦ (1 : ℝ)) x) = (volume s).toReal := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private lemma integrable_abs_sub_stripIndicator_slice_lt {a b t : ℝ} (hab : a < b) :
    Integrable (fun s : ℝ ↦ |stripIndicator s t a - stripIndicator s t b|) := by
  by_cases htb : t < b - a
  · exact ((integrable_indicator_one measurableSet_Icc measure_Icc_lt_top).add
      (integrable_indicator_one measurableSet_Icc measure_Icc_lt_top)).congr
      (ae_of_all _ fun s ↦ (abs_sub_stripIndicator_lt a b s t htb).symm)
  · exact ((integrable_indicator_one measurableSet_Ico measure_Ico_lt_top).add
      (integrable_indicator_one measurableSet_Ioc measure_Ioc_lt_top)).congr
      (ae_of_all _ fun s ↦ (abs_sub_stripIndicator_ge a b s t hab (le_of_not_gt htb)).symm)

private lemma integrable_abs_sub_stripIndicator_slice (a b t : ℝ) :
    Integrable (fun s : ℝ ↦ |stripIndicator s t a - stripIndicator s t b|) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact integrable_abs_sub_stripIndicator_slice_lt hab
  · simp only [sub_self, abs_zero]; exact integrable_zero ℝ ℝ volume
  · have hfn : (fun s : ℝ ↦ |stripIndicator s t a - stripIndicator s t b|) =
        fun s : ℝ ↦ |stripIndicator s t b - stripIndicator s t a| :=
      funext fun s ↦ abs_sub_comm _ _
    rw [hfn]; exact integrable_abs_sub_stripIndicator_slice_lt hba

private lemma integral_abs_sub_stripIndicator_slice_lt {a b t : ℝ} (hab : a < b) (ht : 0 < t) :
    (∫ s : ℝ, |stripIndicator s t a - stripIndicator s t b|) = 2 * min t (b - a) := by
  by_cases htb : t < b - a
  · rw [min_eq_left htb.le,
      integral_congr_ae (ae_of_all _ fun s ↦ abs_sub_stripIndicator_lt a b s t htb),
      integral_add (integrable_indicator_one measurableSet_Icc measure_Icc_lt_top)
        (integrable_indicator_one measurableSet_Icc measure_Icc_lt_top),
      integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  · have hge : b - a ≤ t := le_of_not_gt htb
    rw [min_eq_right hge,
      integral_congr_ae (ae_of_all _ fun s ↦ abs_sub_stripIndicator_ge a b s t hab hge),
      integral_add (integrable_indicator_one measurableSet_Ico measure_Ico_lt_top)
        (integrable_indicator_one measurableSet_Ioc measure_Ioc_lt_top),
      integral_indicator_one measurableSet_Ico, integral_indicator_one measurableSet_Ioc,
      Real.volume_Ico, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    ring

private lemma integral_abs_sub_stripIndicator_slice (a b t : ℝ) (ht : 0 < t) :
    (∫ s : ℝ, |stripIndicator s t a - stripIndicator s t b|) = 2 * min t |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_of_neg (sub_neg.mpr hab), neg_sub]
    exact integral_abs_sub_stripIndicator_slice_lt hab ht
  · simp [ht.le]
  · rw [abs_of_pos (sub_pos.mpr hba)]
    simpa [abs_sub_comm] using integral_abs_sub_stripIndicator_slice_lt hba ht

private lemma integrableOn_min_rpow {p δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hδ : 0 ≤ δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 2) * (2 * min t δ)) (Ioi 0) := by
  rcases eq_or_lt_of_le hδ with rfl | hδpos
  · refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [min_eq_right (mem_Ioi.mp ht).le, mul_zero, mul_zero]
  · rw [← Ioc_union_Ioi_eq_Ioi hδpos.le]
    refine IntegrableOn.union ?_ ?_
    · have hr1 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Ioc 0 δ) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hδpos).mpr (by linarith)).congr_set_ae
          Ioo_ae_eq_Ioc.symm
      refine IntegrableOn.congr_fun (hr1.const_mul 2) (fun t ht ↦ ?_) measurableSet_Ioc
      rw [min_eq_left ht.2, show t ^ (p - 1) = t ^ (p - 2) * t by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one ht.1.ne']]
      ring
    · have hr2 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 2)) (Ioi δ) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hδpos
      refine IntegrableOn.congr_fun (hr2.const_mul (2 * δ)) (fun t ht ↦ ?_) measurableSet_Ioi
      rw [min_eq_right (mem_Ioi.mp ht).le]; ring

private lemma integral_min_rpow {p δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hδ : 0 < δ) :
    (p * (1 - p) / 2) * ∫ t in Ioi (0 : ℝ), t ^ (p - 2) * (2 * min t δ) = δ ^ p := by
  have hint_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (p - 2) * (2 * min t δ)) (Ioc 0 δ) :=
    (integrableOn_min_rpow hp₀ hp₁ hδ.le).mono_set Ioc_subset_Ioi_self
  have hint_ioi : IntegrableOn (fun t : ℝ ↦ t ^ (p - 2) * (2 * min t δ)) (Ioi δ) :=
    (integrableOn_min_rpow hp₀ hp₁ hδ.le).mono_set (Ioi_subset_Ioi hδ.le)
  have heq_ioc : ∫ t in Ioc (0 : ℝ) δ, t ^ (p - 2) * (2 * min t δ) = 2 * (δ ^ p / p) := by
    have hcongr : ∫ t in Ioc (0 : ℝ) δ, t ^ (p - 2) * (2 * min t δ) =
        ∫ t in Ioc (0 : ℝ) δ, 2 * t ^ (p - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [min_eq_left ht.2, show t ^ (p - 1) = t ^ (p - 2) * t by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one ht.1.ne']]
      ring
    rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hδ.le,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)),
      show p - 1 + 1 = p by ring, Real.zero_rpow hp₀.ne', sub_zero]
  have heq_ioi : ∫ t in Ioi δ, t ^ (p - 2) * (2 * min t δ) = 2 * (δ ^ p / (1 - p)) := by
    have hcongr : ∫ t in Ioi δ, t ^ (p - 2) * (2 * min t δ) =
        ∫ t in Ioi δ, (2 * δ) * t ^ (p - 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [min_eq_right (mem_Ioi.mp ht).le]; ring
    rw [hcongr, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hδ]
    have hp1_ne : p - 2 + 1 ≠ 0 := by linarith
    have h1mp_ne : 1 - p ≠ 0 := by linarith
    have hpow : δ ^ (p - 2 + 1) * δ = δ ^ p := by rw [← Real.rpow_add_one hδ.ne']; congr 1; ring
    calc (2 * δ) * (-δ ^ (p - 2 + 1) / (p - 2 + 1))
        = 2 * ((δ ^ (p - 2 + 1) * δ) / (1 - p)) := by field_simp [hp1_ne, h1mp_ne]; ring
      _ = 2 * (δ ^ p / (1 - p)) := by rw [hpow]
  rw [← Ioc_union_Ioi_eq_Ioi hδ.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc hint_ioi,
    heq_ioc, heq_ioi]
  have hp_ne : p ≠ 0 := hp₀.ne'; have h1mp_ne : 1 - p ≠ 0 := by linarith
  field_simp [hp_ne, h1mp_ne]; ring

/-- Measure $d\mu_p(s, t) = \frac{p(1-p)}{2}\,ds\,t^{p-2}\,dt$ on $\mathbb{R} \times (0, \infty)$
for `lem:representation-p-01` and `lem:desired-ineq-12`. -/
def stripMeasure (p : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (p * (1 - p) / 2)) •
    (volume.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun t ↦ ENNReal.ofReal (t ^ (p - 2))))

/-- Definitional unfolding of `stripMeasure`. -/
theorem stripMeasure_def (p : ℝ) :
    stripMeasure p =
      (ENNReal.ofReal (p * (1 - p) / 2)) •
        (volume.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity
          fun t ↦ ENNReal.ofReal (t ^ (p - 2)))) := by rfl

private abbrev stripTimeMeasure (p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (t ^ (p - 2))

/-- Every `stripMeasure p` is $\sigma$-finite. -/
instance instSigmaFiniteStripMeasure (p : ℝ) : SigmaFinite (stripMeasure p) := by
  rw [stripMeasure_def]
  have hnn : ENNReal.ofReal (p * (1 - p) / 2) =
      ((Real.toNNReal (p * (1 - p) / 2) : ℝ≥0) : ℝ≥0∞) := rfl
  have : SigmaFinite ((volume : Measure ℝ).prod
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (t ^ (p - 2)))) :=
    inferInstance
  rw [hnn]; exact SMul.sigmaFinite (Real.toNNReal (p * (1 - p) / 2))

/-- Explicit theorem wrapper for `SigmaFinite (stripMeasure p)`. -/
theorem sigmaFinite_stripMeasure (p : ℝ) : SigmaFinite (stripMeasure p) := inferInstance

private lemma integrable_abs_sub_stripIndicator_base {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ |stripIndicator z.1 z.2 a - stripIndicator z.1 z.2 b|)
      ((volume : Measure ℝ).prod (stripTimeMeasure p)) := by
  have hm : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ |stripIndicator z.1 z.2 a - stripIndicator z.1 z.2 b|)
      ((volume : Measure ℝ).prod (stripTimeMeasure p)) :=
    (measurable_abs_sub_stripIndicator a b).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  refine ⟨ae_of_all _ fun t ↦ integrable_abs_sub_stripIndicator_slice a b t, ?_⟩
  have hd_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 2))
  have hd_top : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ENNReal.ofReal (t ^ (p - 2)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff hd_meas hd_top]
  refine (integrableOn_min_rpow hp₀ hp₁ (abs_nonneg (a - b))).congr_fun (fun t ht ↦ ?_)
    measurableSet_Ioi
  have ht₀ : 0 < t := mem_Ioi.mp ht
  have hnorm : (∫ s : ℝ, ‖|stripIndicator s t a - stripIndicator s t b|‖) =
      2 * min t |a - b| := by
    simp_rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact integral_abs_sub_stripIndicator_slice a b t ht₀
  rw [hnorm, ENNReal.toReal_ofReal (Real.rpow_nonneg ht₀.le _)]; ring

/-- Integrability of $|1_{[s, s+t]}(a) - 1_{[s, s+t]}(b)|$ under `stripMeasure p` for
$0 < p < 1$. -/
theorem integrable_abs_sub_stripIndicator {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ |stripIndicator z.1 z.2 a - stripIndicator z.1 z.2 b|)
      (stripMeasure p) := by
  have hc₀ : 0 < p * (1 - p) / 2 := by positivity
  rw [stripMeasure_def]
  exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hc₀).ne' ENNReal.ofReal_ne_top).mpr
    (integrable_abs_sub_stripIndicator_base hp₀ hp₁ a b)

/-- Iterated double-integral form of `lem:representation-p-01`: for $0 < p < 1$ and
$a, b \in \mathbb{R}$,
$|a - b|^p = \frac{p(1-p)}{2} \int_0^\infty t^{p-2} \left(\int_{\mathbb{R}}
|1_{[s, s+t]}(a) - 1_{[s, s+t]}(b)|\,ds\right) dt$. -/
theorem rpow_abs_sub_eq_iterated_integral_strip {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (a b : ℝ) :
    |a - b| ^ p = (p * (1 - p) / 2) * ∫ t in Ioi (0 : ℝ),
      t ^ (p - 2) * ∫ s : ℝ, |stripIndicator s t a - stripIndicator s t b| := by
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (p - 2) *
      (∫ s : ℝ, |stripIndicator s t a - stripIndicator s t b|) =
      ∫ t in Ioi (0 : ℝ), t ^ (p - 2) * (2 * min t |a - b|) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [integral_abs_sub_stripIndicator_slice a b t (mem_Ioi.mp ht)]
  rw [hcongr]
  rcases eq_or_ne a b with rfl | hab
  · have hz : ∀ t ∈ Ioi (0 : ℝ), t ^ (p - 2) * (2 * min t |a - a|) = 0 := fun t ht ↦ by
      simp [(mem_Ioi.mp ht).le]
    rw [setIntegral_eq_zero_of_forall_eq_zero hz, mul_zero, sub_self, abs_zero,
      Real.zero_rpow hp₀.ne']
  · exact (integral_min_rpow hp₀ hp₁ (abs_pos.mpr (sub_ne_zero.mpr hab))).symm

/-- Product-measure form of `lem:representation-p-01`: for $0 < p < 1$ and $a, b \in \mathbb{R}$,
$|a - b|^p = \int |1_{[s, s+t]}(a) - 1_{[s, s+t]}(b)|\,d\mu_p(s, t)$. -/
theorem rpow_abs_sub_eq_integral_stripMeasure {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (a b : ℝ) :
    |a - b| ^ p =
      ∫ z : ℝ × ℝ, |stripIndicator z.1 z.2 a - stripIndicator z.1 z.2 b| ∂(stripMeasure p) := by
  have hc₀ : 0 ≤ p * (1 - p) / 2 := by positivity
  have hbase := integrable_abs_sub_stripIndicator_base hp₀ hp₁ a b
  have hd_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 2))
  have hd_top : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ENNReal.ofReal (t ^ (p - 2)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [stripMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hc₀, smul_eq_mul]
  change |a - b| ^ p = (p * (1 - p) / 2) *
    ∫ z : ℝ × ℝ, |stripIndicator z.1 z.2 a - stripIndicator z.1 z.2 b|
      ∂((volume : Measure ℝ).prod (stripTimeMeasure p))
  rw [integral_prod_symm _ hbase, integral_withDensity_eq_integral_toReal_smul hd_meas hd_top,
    rpow_abs_sub_eq_iterated_integral_strip hp₀ hp₁ a b]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (mem_Ioi.mp ht).le _)]

end StripRepresentation

section BinaryDeterminantIdentity

private lemma det_finThree_rows (r0 r1 r2 : Fin 3 → ℝ) :
    (Matrix.of ![r0, r1, r2]).det =
      r0 0 * r1 1 * r2 2 - r0 0 * r1 2 * r2 1
      - r0 1 * r1 0 * r2 2 + r0 1 * r1 2 * r2 0
      + r0 2 * r1 0 * r2 1 - r0 2 * r1 1 * r2 0 := by
  rw [Matrix.det_fin_three]; rfl

/-- Symmetric triangle excess $X_i = \frac{1}{2}(|f_i - f_j| + |f_i - f_k| - |f_j - f_k|)$ for
$f : \mathrm{Fin}\,3 \to \mathbb{R}$ and $i \in \mathrm{Fin}\,3$. -/
def triExcess (f : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (|f i - f (i + 1)| + |f i - f (i + 2)| - |f (i + 1) - f (i + 2)|) / 2

/-- Definitional unfolding of `triExcess`. -/
theorem triExcess_def (f : Fin 3 → ℝ) (i : Fin 3) :
    triExcess f i =
      (|f i - f (i + 1)| + |f i - f (i + 2)| - |f (i + 1) - f (i + 2)|) / 2 := by rfl

/-- Explicit expansion of `triExcess f 0`. -/
@[simp]
theorem triExcess_zero (f : Fin 3 → ℝ) :
    triExcess f 0 = (|f 0 - f 1| + |f 0 - f 2| - |f 1 - f 2|) / 2 := by simp [triExcess_def]

/-- Explicit expansion of `triExcess f 1`. -/
@[simp]
theorem triExcess_one (f : Fin 3 → ℝ) :
    triExcess f 1 = (|f 1 - f 2| + |f 1 - f 0| - |f 2 - f 0|) / 2 := by simp [triExcess_def]

/-- Explicit expansion of `triExcess f 2`. -/
@[simp]
theorem triExcess_two (f : Fin 3 → ℝ) :
    triExcess f 2 = (|f 2 - f 0| + |f 2 - f 1| - |f 0 - f 1|) / 2 := by simp [triExcess_def]

/-- Nonnegativity of `triExcess`. -/
theorem triExcess_nonneg (f : Fin 3 → ℝ) (i : Fin 3) : 0 ≤ triExcess f i := by
  rw [triExcess_def]
  have htri : |f (i + 1) - f (i + 2)| ≤ |f i - f (i + 1)| + |f i - f (i + 2)| := by
    calc |f (i + 1) - f (i + 2)|
        = |(f (i + 1) - f i) + (f i - f (i + 2))| := by ring_nf
      _ ≤ |f (i + 1) - f i| + |f i - f (i + 2)| := abs_add_le _ _
      _ = |f i - f (i + 1)| + |f i - f (i + 2)| := by rw [abs_sub_comm]
  linarith

private lemma binary_triExcess_cases (x : Fin 3 → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    (x 0 = x 1 ∧ x 1 = x 2 ∧ ∀ i, triExcess x i = 0) ∨
      (∃ m : Fin 3, (∀ i, triExcess x i = if i = m then 1 else 0) ∧
        (∀ i, x i = if i = m then x m else 1 - x m)) := by
  rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> rcases hx 2 with h2 | h2
  · left; exact ⟨by linarith, by linarith, fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · right; exact ⟨2, fun i ↦ by fin_cases i <;> simp [h0, h1, h2],
      fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · right; exact ⟨1, fun i ↦ by fin_cases i <;> simp [h0, h1, h2],
      fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · right; exact ⟨0, fun i ↦ by fin_cases i <;> simp [h0, h1, h2],
      fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · right; exact ⟨0, fun i ↦ by fin_cases i <;> simp [h0, h1, h2],
      fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · right; exact ⟨1, fun i ↦ by fin_cases i <;> simp [h0, h1, h2],
      fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · right; exact ⟨2, fun i ↦ by fin_cases i <;> simp [h0, h1, h2],
      fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩
  · left; exact ⟨by linarith, by linarith, fun i ↦ by fin_cases i <;> simp [h0, h1, h2]⟩

/-- Binary $3 \times 3$ determinant identity (`lem:desired-ineq-12-01`): for any
$x, y : \mathrm{Fin}\,3 \to \{0, 1\}$,
$|\det(\mathbf{1}, x, y)| = \sum_{i \ne j} X_i Y_j$. -/
theorem abs_det_finThree_ones_eq_sum_triExcess {x y : Fin 3 → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1) :
    |(Matrix.of ![![1, 1, 1], x, y]).det| =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, triExcess x i * triExcess y j := by
  have hsum_expand : ∀ (X Y : Fin 3 → ℝ),
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, X i * Y j) =
        X 0 * (Y 1 + Y 2) + X 1 * (Y 0 + Y 2) + X 2 * (Y 0 + Y 1) := by
    intro X Y; rw [Fin.sum_univ_three]
    have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [e0, e1, e2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]; ring
  rw [hsum_expand]
  rcases binary_triExcess_cases x hx with ⟨hx01, hx12, hX0⟩ | ⟨m, hX, hxform⟩
  · have hdet : (Matrix.of ![![1, 1, 1], x, y]).det = 0 := by
      rw [det_finThree_rows]; simp [hx01, hx12]
    rw [hdet, abs_zero, hX0 0, hX0 1, hX0 2]; ring
  rcases binary_triExcess_cases y hy with ⟨hy01, hy12, hY0⟩ | ⟨n, hY, hyform⟩
  · have hdet : (Matrix.of ![![1, 1, 1], x, y]).det = 0 := by
      rw [det_finThree_rows]; simp [hy01, hy12]; ring
    rw [hdet, abs_zero, hY0 0, hY0 1, hY0 2]; ring
  have hdet_eq : (Matrix.of ![![1, 1, 1], x, y]).det =
      (2 * x m - 1) * (2 * y n - 1) *
        (Matrix.of ![![1, 1, 1], fun i ↦ if i = m then (1 : ℝ) else 0,
          fun i ↦ if i = n then (1 : ℝ) else 0]).det := by
    rw [det_finThree_rows, det_finThree_rows]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_mul]
    rw [hxform 0, hxform 1, hxform 2, hyform 0, hyform 1, hyform 2]
    fin_cases m <;> fin_cases n <;> simp <;> ring
  have hpm1 : |(2 * x m - 1) * (2 * y n - 1)| = 1 := by
    rcases hx m with hxm | hxm <;> rcases hy n with hyn | hyn <;> simp [hxm, hyn] <;> norm_num
  rw [hdet_eq, abs_mul, hpm1, one_mul, hX 0, hX 1, hX 2, hY 0, hY 1, hY 2, det_finThree_rows]
  fin_cases m <;> fin_cases n <;> simp

end BinaryDeterminantIdentity

section PowerDeterminantInequality

/-- Power-weighted symmetric triangle excess
$A_i = \frac{1}{2}(|f_i - f_j|^p + |f_i - f_k|^p - |f_j - f_k|^p)$ for
$f : \mathrm{Fin}\,3 \to \mathbb{R}$. -/
def triExcessPow (p : ℝ) (f : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (|f i - f (i + 1)| ^ p + |f i - f (i + 2)| ^ p - |f (i + 1) - f (i + 2)| ^ p) / 2

/-- Definitional unfolding of `triExcessPow`. -/
theorem triExcessPow_def (p : ℝ) (f : Fin 3 → ℝ) (i : Fin 3) :
    triExcessPow p f i =
      (|f i - f (i + 1)| ^ p + |f i - f (i + 2)| ^ p -
        |f (i + 1) - f (i + 2)| ^ p) / 2 := by rfl

/-- At exponent $p = 1$, `triExcessPow 1` reduces to `triExcess`. -/
@[simp]
theorem triExcessPow_one (f : Fin 3 → ℝ) (i : Fin 3) :
    triExcessPow 1 f i = triExcess f i := by simp [triExcessPow_def, triExcess_def]

/-- Nonnegativity of `triExcessPow p` for $0 \le p \le 1$. -/
theorem triExcessPow_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (f : Fin 3 → ℝ) (i : Fin 3) : 0 ≤ triExcessPow p f i := by
  rw [triExcessPow_def]
  have htri : |f (i + 1) - f (i + 2)| ≤ |f i - f (i + 1)| + |f i - f (i + 2)| := by
    calc |f (i + 1) - f (i + 2)|
        = |(f (i + 1) - f i) + (f i - f (i + 2))| := by ring_nf
      _ ≤ |f (i + 1) - f i| + |f i - f (i + 2)| := abs_add_le _ _
      _ = |f i - f (i + 1)| + |f i - f (i + 2)| := by rw [abs_sub_comm]
  have hrpow : |f (i + 1) - f (i + 2)| ^ p ≤ |f i - f (i + 1)| ^ p + |f i - f (i + 2)| ^ p :=
    (Real.rpow_le_rpow (abs_nonneg _) htri hp₀).trans
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp₀ hp₁)
  linarith

private lemma sum_triExcessPow_expand (p : ℝ) (a b : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, triExcessPow p a i * triExcessPow p b j) =
      triExcessPow p a 0 * (triExcessPow p b 1 + triExcessPow p b 2) +
      triExcessPow p a 1 * (triExcessPow p b 0 + triExcessPow p b 2) +
      triExcessPow p a 2 * (triExcessPow p b 0 + triExcessPow p b 1) := by
  rw [Fin.sum_univ_three]
  have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [e0, e1, e2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]; ring

private lemma triExcessPow_comp_equiv (p : ℝ) (f : Fin 3 → ℝ) (σ : Fin 3 ≃ Fin 3) (i : Fin 3) :
    triExcessPow p (f ∘ σ) i = triExcessPow p f (σ i) := by
  simp only [triExcessPow_def, Function.comp_apply]
  have h01 : σ i ≠ σ (i + 1) := σ.injective.ne (by fin_cases i <;> decide)
  have h02 : σ i ≠ σ (i + 2) := σ.injective.ne (by fin_cases i <;> decide)
  have h12 : σ (i + 1) ≠ σ (i + 2) := σ.injective.ne (by fin_cases i <;> decide)
  have hbc : (σ (i + 1) = σ i + 1 ∧ σ (i + 2) = σ i + 2) ∨
      (σ (i + 1) = σ i + 2 ∧ σ (i + 2) = σ i + 1) := by
    generalize σ i = a at h01 h02 ⊢; generalize σ (i + 1) = b at h01 h12 ⊢
    generalize σ (i + 2) = c at h02 h12 ⊢; revert a b c h01 h02 h12; decide
  rcases hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · simp only [hb, hc]
  · simp only [hb, hc, abs_sub_comm (f (σ i + 2)) (f (σ i + 1))]; ring

private lemma sum_triExcessPow_comp_equiv (p : ℝ) (a b : Fin 3 → ℝ) (σ : Fin 3 ≃ Fin 3) :
    (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        triExcessPow p (a ∘ σ) i * triExcessPow p (b ∘ σ) j) =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, triExcessPow p a i * triExcessPow p b j := by
  have hinner : ∀ i : Fin 3,
      (∑ j ∈ Finset.univ.erase i, triExcessPow p (a ∘ σ) i * triExcessPow p (b ∘ σ) j) =
        ∑ j ∈ Finset.univ.erase (σ i), triExcessPow p a (σ i) * triExcessPow p b j := fun i ↦
    Finset.sum_equiv σ (fun j ↦ by simp [σ.injective.eq_iff]) fun j _ ↦ by
      rw [triExcessPow_comp_equiv, triExcessPow_comp_equiv]
  simp_rw [hinner]
  exact Equiv.sum_comp σ
    (fun i ↦ ∑ j ∈ Finset.univ.erase i, triExcessPow p a i * triExcessPow p b j)

private lemma abs_det_finThree_ones_comp_equiv (a b : Fin 3 → ℝ) (σ : Fin 3 ≃ Fin 3) :
    |(Matrix.of ![![1, 1, 1], a ∘ σ, b ∘ σ]).det| = |(Matrix.of ![![1, 1, 1], a, b]).det| := by
  have h1 : ∀ k : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) k = 1 := fun k ↦ by fin_cases k <;> rfl
  have hsub : Matrix.of ![![1, 1, 1], a ∘ σ, b ∘ σ] =
      (Matrix.of ![![1, 1, 1], a, b]).submatrix (Equiv.refl (Fin 3)) σ := by
    ext r s; fin_cases r
    · simp [h1 s, h1 (σ s)]
    · simp
    · simp
  rw [hsub, Matrix.abs_det_submatrix_equiv_equiv]

private lemma sum_triExcessPow_swap (p : ℝ) (a b : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, triExcessPow p b i * triExcessPow p a j) =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, triExcessPow p a i * triExcessPow p b j := by
  rw [sum_triExcessPow_expand, sum_triExcessPow_expand]; ring

private lemma abs_det_finThree_ones_swap (a b : Fin 3 → ℝ) :
    |(Matrix.of ![![1, 1, 1], b, a]).det| = |(Matrix.of ![![1, 1, 1], a, b]).det| := by
  have hdet : (Matrix.of ![![1, 1, 1], b, a]).det = -(Matrix.of ![![1, 1, 1], a, b]).det := by
    rw [det_finThree_rows, det_finThree_rows]; ring
  rw [hdet, abs_neg]

private lemma triExcessPow_one_sub (p : ℝ) (f : Fin 3 → ℝ) (i : Fin 3) :
    triExcessPow p (fun k ↦ 1 - f k) i = triExcessPow p f i := by
  have hsub : ∀ x y : ℝ, |(1 - x) - (1 - y)| = |x - y| := fun x y ↦ by
    rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
  simp only [triExcessPow_def, hsub]

private lemma abs_det_finThree_ones_one_sub_right (a b : Fin 3 → ℝ) :
    |(Matrix.of ![![1, 1, 1], a, fun k ↦ 1 - b k]).det| =
      |(Matrix.of ![![1, 1, 1], a, b]).det| := by
  have hdet : (Matrix.of ![![1, 1, 1], a, fun k ↦ 1 - b k]).det =
      -(Matrix.of ![![1, 1, 1], a, b]).det := by
    rw [det_finThree_rows, det_finThree_rows]; simp; ring
  rw [hdet, abs_neg]

private lemma abs_det_finThree_ones_one_sub_left (a b : Fin 3 → ℝ) :
    |(Matrix.of ![![1, 1, 1], fun k ↦ 1 - a k, b]).det| =
      |(Matrix.of ![![1, 1, 1], a, b]).det| := by
  rw [abs_det_finThree_ones_swap, abs_det_finThree_ones_one_sub_right, abs_det_finThree_ones_swap]

private lemma triExcessPow_affine (p : ℝ) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (f : Fin 3 → ℝ)
    (i : Fin 3) :
    triExcessPow p (fun k ↦ α * f k + β) i = α ^ p * triExcessPow p f i := by
  have hterm : ∀ x y : ℝ, |(α * x + β) - (α * y + β)| ^ p = α ^ p * |x - y| ^ p :=
    fun x y ↦ by
      rw [show (α * x + β) - (α * y + β) = α * (x - y) by ring, abs_mul, abs_of_nonneg hα,
        Real.mul_rpow hα (abs_nonneg _)]
  simp only [triExcessPow_def, hterm]; ring

private lemma abs_det_finThree_ones_affine_left {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (a b : Fin 3 → ℝ) :
    |(Matrix.of ![![1, 1, 1], fun k ↦ α * a k + β, b]).det| =
      α * |(Matrix.of ![![1, 1, 1], a, b]).det| := by
  have hdet : (Matrix.of ![![1, 1, 1], fun k ↦ α * a k + β, b]).det =
      α * (Matrix.of ![![1, 1, 1], a, b]).det := by
    rw [det_finThree_rows, det_finThree_rows]; simp; ring
  rw [hdet, abs_mul, abs_of_nonneg hα]

private lemma abs_sub_one_of_le_one {x : ℝ} (hx : x ≤ 1) : |x - 1| = 1 - x := by
  rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hx)

private lemma triExcessPow_std_sums {p r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    triExcessPow p ![0, r, 1] 0 + triExcessPow p ![0, r, 1] 1 = r ^ p ∧
    triExcessPow p ![0, r, 1] 0 + triExcessPow p ![0, r, 1] 2 = 1 ∧
    triExcessPow p ![0, r, 1] 1 + triExcessPow p ![0, r, 1] 2 = (1 - r) ^ p := by
  have h01 : |(![0, r, 1] : Fin 3 → ℝ) 0 - ![0, r, 1] 1| = r := by simp [abs_of_nonneg hr0]
  have h02 : |(![0, r, 1] : Fin 3 → ℝ) 0 - ![0, r, 1] 2| = 1 := by simp
  have h10 : |(![0, r, 1] : Fin 3 → ℝ) 1 - ![0, r, 1] 0| = r := by simp [abs_of_nonneg hr0]
  have h12 : |(![0, r, 1] : Fin 3 → ℝ) 1 - ![0, r, 1] 2| = 1 - r := by
    simpa using abs_sub_one_of_le_one hr1
  have h20 : |(![0, r, 1] : Fin 3 → ℝ) 2 - ![0, r, 1] 0| = 1 := by simp
  have h21 : |(![0, r, 1] : Fin 3 → ℝ) 2 - ![0, r, 1] 1| = 1 - r := by
    simpa using abs_of_nonneg (sub_nonneg.mpr hr1)
  simp only [triExcessPow_def, Fin.reduceAdd]
  rw [h01, h02, h10, h12, h20, h21, Real.one_rpow]; refine ⟨by ring, by ring, by ring⟩

private lemma triExcessPow_alt_sums {p s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    triExcessPow p ![0, 1, s] 0 + triExcessPow p ![0, 1, s] 1 = 1 ∧
    triExcessPow p ![0, 1, s] 0 + triExcessPow p ![0, 1, s] 2 = s ^ p ∧
    triExcessPow p ![0, 1, s] 1 + triExcessPow p ![0, 1, s] 2 = (1 - s) ^ p := by
  have h01 : |(![0, 1, s] : Fin 3 → ℝ) 0 - ![0, 1, s] 1| = 1 := by simp
  have h02 : |(![0, 1, s] : Fin 3 → ℝ) 0 - ![0, 1, s] 2| = s := by simp [abs_of_nonneg hs0]
  have h10 : |(![0, 1, s] : Fin 3 → ℝ) 1 - ![0, 1, s] 0| = 1 := by simp
  have h12 : |(![0, 1, s] : Fin 3 → ℝ) 1 - ![0, 1, s] 2| = 1 - s := by
    simpa using abs_of_nonneg (sub_nonneg.mpr hs1)
  have h20 : |(![0, 1, s] : Fin 3 → ℝ) 2 - ![0, 1, s] 0| = s := by simp [abs_of_nonneg hs0]
  have h21 : |(![0, 1, s] : Fin 3 → ℝ) 2 - ![0, 1, s] 1| = 1 - s := by
    simpa using abs_sub_one_of_le_one hs1
  simp only [triExcessPow_def, Fin.reduceAdd]
  rw [h01, h02, h10, h12, h20, h21, Real.one_rpow]; refine ⟨by ring, by ring, by ring⟩

private lemma abs_det_finThree_ones_rpow_case1_ordered {p r s : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hs0 : 0 ≤ s) (hsr : s ≤ r) (hr1 : r ≤ 1) :
    |(Matrix.of ![![1, 1, 1], ![0, r, 1], ![0, s, 1]]).det| ^ p ≤
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        triExcessPow p ![0, r, 1] i * triExcessPow p ![0, s, 1] j := by
  let A : Fin 3 → ℝ := triExcessPow p ![0, r, 1]
  have hr0 : 0 ≤ r := hs0.trans hsr; have hs1 : s ≤ 1 := hsr.trans hr1
  have hA_nn : ∀ i, 0 ≤ A i := fun i ↦ triExcessPow_nonneg hp₀.le hp₁.le _ i
  have hAs := triExcessPow_std_sums (p := p) hr0 hr1
  have hBs := triExcessPow_std_sums (p := p) hs0 hs1
  have hA0_le : A 0 ≤ 1 := by linarith [hA_nn 2, hAs.2.1]
  have hlhs : |(Matrix.of ![![1, 1, 1], ![0, r, 1], ![0, s, 1]]).det| ^ p = (r - s) ^ p := by
    have hdet : (Matrix.of ![![1, 1, 1], ![0, r, 1], ![0, s, 1]]).det = r - s := by
      rw [det_finThree_rows]; simp
    rw [hdet, abs_of_nonneg (sub_nonneg.mpr hsr)]
  rw [hlhs, sum_triExcessPow_expand]
  change (r - s) ^ p ≤
    A 0 * (triExcessPow p ![0, s, 1] 1 + triExcessPow p ![0, s, 1] 2) +
    A 1 * (triExcessPow p ![0, s, 1] 0 + triExcessPow p ![0, s, 1] 2) +
    A 2 * (triExcessPow p ![0, s, 1] 0 + triExcessPow p ![0, s, 1] 1)
  rw [hBs.2.2, hBs.2.1, hBs.1, mul_one]
  let F : ℝ → ℝ := fun t ↦ A 0 * (1 - t) ^ p + A 1 + A 2 * t ^ p - (r - t) ^ p
  suffices hF : 0 ≤ F s by dsimp only [F] at hF; linarith
  have hF0 : F 0 = 0 := by
    simp only [F, sub_zero, Real.one_rpow, mul_one, Real.zero_rpow hp₀.ne', mul_zero, add_zero]
    linarith [hAs.1]
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · linarith [hF0]
  have hcont : ContinuousOn F (Icc 0 s) := by
    refine (((Continuous.const_mul (Continuous.rpow_const (continuous_const.sub continuous_id)
        (fun _ ↦ Or.inr hp₀.le)) _).add continuous_const).add
      (Continuous.const_mul (Continuous.rpow_const continuous_id (fun _ ↦ Or.inr hp₀.le)) _)).sub
      (Continuous.rpow_const (continuous_const.sub continuous_id)
        (fun _ ↦ Or.inr hp₀.le)) |>.continuousOn
  let F' : ℝ → ℝ := fun t ↦
    -(p * A 0 * (1 - t) ^ (p - 1)) + p * A 2 * t ^ (p - 1) + p * (r - t) ^ (p - 1)
  have hderiv : ∀ t ∈ Ioo 0 s, HasDerivAt F (F' t) t := fun t ht ↦ by
    have d1 := (((hasDerivAt_id' t).const_sub 1).rpow_const (p := p)
      (Or.inl (by linarith [ht.2, hsr, hr1]))).const_mul (A 0)
    have d2 := ((hasDerivAt_id' t).rpow_const (p := p) (Or.inl ht.1.ne')).const_mul (A 2)
    have d3 := ((hasDerivAt_id' t).const_sub r).rpow_const (p := p)
      (Or.inl (by linarith [ht.2, hsr]))
    convert ((d1.add_const (A 1)).add d2).sub d3 using 1; dsimp only [F']; ring
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' hs_pos hcont hderiv
  have hF'c : 0 ≤ F' c := by
    have hrpow_le : (1 - c) ^ (p - 1) ≤ (r - c) ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hc.2, hsr]) (by linarith [hr1]) (by linarith)
    have hterm1 : p * A 0 * (1 - c) ^ (p - 1) ≤ p * (r - c) ^ (p - 1) := by
      calc p * A 0 * (1 - c) ^ (p - 1)
          ≤ p * 1 * (1 - c) ^ (p - 1) := by
            gcongr; exact Real.rpow_nonneg (by linarith [hc.2, hsr, hr1]) _
        _ = p * (1 - c) ^ (p - 1) := by ring
        _ ≤ p * (r - c) ^ (p - 1) := by gcongr
    have hterm2 : 0 ≤ p * A 2 * c ^ (p - 1) :=
      mul_nonneg (mul_nonneg hp₀.le (hA_nn 2)) (Real.rpow_nonneg hc.1.le _)
    dsimp only [F']; linarith
  have hsub_nn : 0 ≤ F s - F 0 := (div_nonneg_iff.mp (hc_eq ▸ hF'c)).elim (fun h ↦ h.1)
    (fun h ↦ absurd h.2 (not_le.mpr (sub_pos.mpr hs_pos)))
  linarith [hF0]

private lemma abs_det_finThree_ones_rpow_case1 {p r s : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(Matrix.of ![![1, 1, 1], ![0, r, 1], ![0, s, 1]]).det| ^ p ≤
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        triExcessPow p ![0, r, 1] i * triExcessPow p ![0, s, 1] j := by
  rcases le_total s r with hsr | hrs
  · exact abs_det_finThree_ones_rpow_case1_ordered hp₀ hp₁ hs0 hsr hr1
  · rw [abs_det_finThree_ones_swap, sum_triExcessPow_swap]
    exact abs_det_finThree_ones_rpow_case1_ordered hp₀ hp₁ hr0 hrs hs1

private lemma abs_det_finThree_ones_rpow_case2 {p r s : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(Matrix.of ![![1, 1, 1], ![0, r, 1], ![0, 1, s]]).det| ^ p ≤
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        triExcessPow p ![0, r, 1] i * triExcessPow p ![0, 1, s] j := by
  let A : Fin 3 → ℝ := triExcessPow p ![0, r, 1]
  have hA_nn : ∀ i, 0 ≤ A i := fun i ↦ triExcessPow_nonneg hp₀.le hp₁.le _ i
  have hAs := triExcessPow_std_sums (p := p) hr0 hr1
  have hBs := triExcessPow_alt_sums (p := p) hs0 hs1
  have hrs1 : r * s ≤ 1 := by nlinarith
  have hlhs : |(Matrix.of ![![1, 1, 1], ![0, r, 1], ![0, 1, s]]).det| ^ p = (1 - r * s) ^ p := by
    have hdet : (Matrix.of ![![1, 1, 1], ![0, r, 1], ![0, 1, s]]).det = -(1 - r * s) := by
      rw [det_finThree_rows]; simp
    rw [hdet, abs_neg, abs_of_nonneg (sub_nonneg.mpr hrs1)]
  rw [hlhs, sum_triExcessPow_expand]
  change (1 - r * s) ^ p ≤
    A 0 * (triExcessPow p ![0, 1, s] 1 + triExcessPow p ![0, 1, s] 2) +
    A 1 * (triExcessPow p ![0, 1, s] 0 + triExcessPow p ![0, 1, s] 2) +
    A 2 * (triExcessPow p ![0, 1, s] 0 + triExcessPow p ![0, 1, s] 1)
  rw [hBs.2.2, hBs.2.1, hBs.1, mul_one]
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · have hA0 : A 0 = 1 := by simp only [A, triExcessPow_def]; simp [Real.zero_rpow hp₀.ne']
    have hA1 : A 1 = 0 := by simp only [A, triExcessPow_def]; simp [Real.zero_rpow hp₀.ne']
    have hA2 : A 2 = 0 := by simp only [A, triExcessPow_def]; simp [Real.zero_rpow hp₀.ne']
    rw [hA0, hA1, hA2]; simp
  let F : ℝ → ℝ := fun t ↦ A 0 * (1 - t) ^ p + A 1 * t ^ p + A 2 - (1 - r * t) ^ p
  suffices hF : 0 ≤ F s by dsimp only [F] at hF; linarith
  have hF0 : F 0 = 0 := by
    simp only [F, sub_zero, Real.one_rpow, mul_one, Real.zero_rpow hp₀.ne', mul_zero, add_zero]
    linarith [hAs.2.1]
  have hF1 : F 1 = 0 := by
    simp only [F, sub_self, Real.zero_rpow hp₀.ne', mul_zero, zero_add, Real.one_rpow, mul_one]
    linarith [hAs.2.2]
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · linarith [hF0]
  rcases eq_or_lt_of_le hs1 with rfl | hs_lt
  · linarith [hF1]
  have hcont : ContinuousOn F (Icc 0 1) := by
    refine (((Continuous.const_mul (Continuous.rpow_const (continuous_const.sub continuous_id)
        (fun _ ↦ Or.inr hp₀.le)) _).add
      (Continuous.const_mul (Continuous.rpow_const continuous_id (fun _ ↦ Or.inr hp₀.le)) _)).add
      continuous_const).sub
      (Continuous.rpow_const (continuous_const.sub (continuous_const.mul continuous_id))
        (fun _ ↦ Or.inr hp₀.le)) |>.continuousOn
  let H : ℝ → ℝ := fun t ↦
    -(A 0) + A 1 * ((1 - t) / t) ^ (1 - p) + r * ((1 - t) / (1 - r * t)) ^ (1 - p)
  let F' : ℝ → ℝ := fun t ↦ p * (1 - t) ^ (p - 1) * H t
  have hderiv : ∀ t ∈ Ioo 0 1, HasDerivAt F (F' t) t := fun t ht ↦ by
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1mrt_pos : 0 < 1 - r * t := by nlinarith [ht.1, ht.2]
    have d1 := (((hasDerivAt_id' t).const_sub 1).rpow_const (p := p)
      (Or.inl h1mt_pos.ne')).const_mul (A 0)
    have d2 := ((hasDerivAt_id' t).rpow_const (p := p) (Or.inl ht.1.ne')).const_mul (A 1)
    have d3 := (((hasDerivAt_id' t).const_mul r).const_sub 1).rpow_const (p := p)
      (Or.inl h1mrt_pos.ne')
    have hp_div : ∀ {u : ℝ}, 0 < u →
        (1 - t) ^ (p - 1) * ((1 - t) / u) ^ (1 - p) = u ^ (p - 1) := fun {u} hu ↦ by
      rw [Real.div_rpow h1mt_pos.le hu.le, div_eq_mul_inv, ← Real.rpow_neg hu.le, neg_sub,
        ← mul_assoc, ← Real.rpow_add h1mt_pos, show p - 1 + (1 - p) = 0 by ring,
        Real.rpow_zero, one_mul]
    convert ((d1.add d2).add_const (A 2)).sub d3 using 1; dsimp only [F', H]
    calc p * (1 - t) ^ (p - 1) *
          (-A 0 + A 1 * ((1 - t) / t) ^ (1 - p) + r * ((1 - t) / (1 - r * t)) ^ (1 - p))
        = -(p * A 0 * (1 - t) ^ (p - 1)) +
            p * A 1 * ((1 - t) ^ (p - 1) * ((1 - t) / t) ^ (1 - p)) +
            p * r * ((1 - t) ^ (p - 1) * ((1 - t) / (1 - r * t)) ^ (1 - p)) := by ring
      _ = A 0 * (-1 * p * (1 - t) ^ (p - 1)) + A 1 * (1 * p * t ^ (p - 1)) -
            -(r * 1) * p * (1 - r * t) ^ (p - 1) := by
          rw [hp_div ht.1, hp_div h1mrt_pos]; ring
  have hH_anti : AntitoneOn H (Ioo 0 1) := by
    intro x hx y hy hxy
    have h1my_pos : 0 < 1 - y := sub_pos.mpr hy.2
    have h1mrx_pos : 0 < 1 - r * x := by nlinarith [hx.1, hx.2]
    have h1mry_pos : 0 < 1 - r * y := by nlinarith [hy.1, hy.2]
    have hratio1 : (1 - y) / y ≤ (1 - x) / x := by rw [div_le_div_iff₀ hy.1 hx.1]; nlinarith
    have hratio2 : (1 - y) / (1 - r * y) ≤ (1 - x) / (1 - r * x) := by
      rw [div_le_div_iff₀ h1mry_pos h1mrx_pos]
      have hdiff : (1 - x) * (1 - r * y) - (1 - y) * (1 - r * x) = (y - x) * (1 - r) := by ring
      nlinarith [sub_nonneg.mpr hxy, sub_pos.mpr hr_lt]
    have hp1_nn : 0 ≤ 1 - p := by linarith
    have hrpow1 := Real.rpow_le_rpow (div_nonneg h1my_pos.le hy.1.le) hratio1 hp1_nn
    have hrpow2 := Real.rpow_le_rpow (div_nonneg h1my_pos.le h1mry_pos.le) hratio2 hp1_nn
    dsimp only [H]; gcongr; exact hA_nn 1
  rcases le_total 0 (H s) with hHs | hHs
  · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' hs_pos
      (hcont.mono (Icc_subset_Icc_right hs_lt.le))
      (fun t ht ↦ hderiv t ⟨ht.1, ht.2.trans hs_lt⟩)
    have hHc : 0 ≤ H c := hHs.trans (hH_anti ⟨hc.1, hc.2.trans hs_lt⟩ ⟨hs_pos, hs_lt⟩ hc.2.le)
    have hF'c : 0 ≤ F' c :=
      mul_nonneg (mul_nonneg hp₀.le (Real.rpow_nonneg (by linarith [hc.2, hs_lt]) _)) hHc
    have hsub_nn : 0 ≤ F s - F 0 := (div_nonneg_iff.mp (hc_eq ▸ hF'c)).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_le.mpr (sub_pos.mpr hs_pos)))
    linarith [hF0]
  · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' hs_lt
      (hcont.mono (Icc_subset_Icc_left hs_pos.le))
      (fun t ht ↦ hderiv t ⟨hs_pos.trans ht.1, ht.2⟩)
    have hHc : H c ≤ 0 := (hH_anti ⟨hs_pos, hs_lt⟩ ⟨hs_pos.trans hc.1, hc.2⟩ hc.1.le).trans hHs
    have hF'c : F' c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hp₀.le (Real.rpow_nonneg (by linarith [hc.2]) _)) hHc
    have hsub_np : F 1 - F s ≤ 0 := (div_nonpos_iff.mp (hc_eq ▸ hF'c)).elim
      (fun h ↦ absurd h.2 (not_le.mpr (sub_pos.mpr hs_lt))) (fun h ↦ h.1)
    linarith [hF1]

private lemma swap02_val_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide

private lemma abs_det_finThree_ones_rpow_swap02 {p r : ℝ} (b : Fin 3 → ℝ)
    (h1 : |(Matrix.of ![![1, 1, 1], ![0, 1 - r, 1],
        fun k ↦ 1 - (b ∘ Equiv.swap 0 2) k]).det| ^ p ≤
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, triExcessPow p ![0, 1 - r, 1] i *
        triExcessPow p (fun k ↦ 1 - (b ∘ Equiv.swap 0 2) k) j) :
    |(Matrix.of ![![1, 1, 1], ![0, r, 1], b]).det| ^ p ≤ ∑ i : Fin 3,
      ∑ j ∈ Finset.univ.erase i, triExcessPow p ![0, r, 1] i * triExcessPow p b j := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  rw [← abs_det_finThree_ones_comp_equiv ![0, r, 1] b e,
    ← sum_triExcessPow_comp_equiv p ![0, r, 1] b e,
    ← abs_det_finThree_ones_one_sub_left (![0, r, 1] ∘ e) (b ∘ e),
    ← abs_det_finThree_ones_one_sub_right (fun k ↦ 1 - (![0, r, 1] ∘ e) k) (b ∘ e)]
  simp_rw [← triExcessPow_one_sub p (![0, r, 1] ∘ e), ← triExcessPow_one_sub p (b ∘ e)]
  have ha_eq : (fun k ↦ 1 - (![0, r, 1] ∘ e) k) = ![0, 1 - r, 1] := by
    ext k; fin_cases k <;> simp [e, swap02_val_1]
  rwa [ha_eq]

private lemma abs_det_finThree_ones_rpow_swap02_keepB {p r : ℝ} (b : Fin 3 → ℝ)
    (h1 : |(Matrix.of ![![1, 1, 1], ![0, 1 - r, 1], b ∘ Equiv.swap 0 2]).det| ^ p ≤
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, triExcessPow p ![0, 1 - r, 1] i *
        triExcessPow p (b ∘ Equiv.swap 0 2) j) :
    |(Matrix.of ![![1, 1, 1], ![0, r, 1], b]).det| ^ p ≤ ∑ i : Fin 3,
      ∑ j ∈ Finset.univ.erase i, triExcessPow p ![0, r, 1] i * triExcessPow p b j := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  rw [← abs_det_finThree_ones_comp_equiv ![0, r, 1] b e,
    ← sum_triExcessPow_comp_equiv p ![0, r, 1] b e,
    ← abs_det_finThree_ones_one_sub_left (![0, r, 1] ∘ e) (b ∘ e)]
  simp_rw [← triExcessPow_one_sub p (![0, r, 1] ∘ e)]
  have ha_eq : (fun k ↦ 1 - (![0, r, 1] ∘ e) k) = ![0, 1 - r, 1] := by
    ext k; fin_cases k <;> simp [e, swap02_val_1]
  rwa [ha_eq]

private lemma abs_det_finThree_ones_rpow_normalized {p r s : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (π : Fin 3 ≃ Fin 3) :
    |(Matrix.of ![![1, 1, 1], ![0, r, 1], ![0, s, 1] ∘ π]).det| ^ p ≤
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        triExcessPow p ![0, r, 1] i * triExcessPow p (![0, s, 1] ∘ π) j := by
  have h1r0 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have h1r1 : 1 - r ≤ 1 := by linarith
  have h1s0 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have h1s1 : 1 - s ≤ 1 := by linarith
  have hcase : (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2) ∨ (π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1) ∨
      (π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2) ∨ (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨
      (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) ∨ (π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0) := by
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
    generalize π 0 = a at h01 h02; generalize π 1 = b at h01 h12
    generalize π 2 = c at h02 h12; revert a b c h01 h02 h12; decide
  rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have hcomp : ![0, s, 1] ∘ π = ![0, s, 1] := by ext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hcomp]; exact abs_det_finThree_ones_rpow_case1 hp₀ hp₁ hr0 hr1 hs0 hs1
  · have hcomp : ![0, s, 1] ∘ π = ![0, 1, s] := by ext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hcomp]; exact abs_det_finThree_ones_rpow_case2 hp₀ hp₁ hr0 hr1 hs0 hs1
  · have hcomp : ![0, s, 1] ∘ π = ![s, 0, 1] := by ext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hcomp]; refine abs_det_finThree_ones_rpow_swap02 ![s, 0, 1] ?_
    have hb_eq : (fun k ↦ 1 - (![s, 0, 1] ∘ Equiv.swap 0 2) k) = ![0, 1, 1 - s] := by
      ext k; fin_cases k <;> simp [swap02_val_1]
    rw [hb_eq]; exact abs_det_finThree_ones_rpow_case2 hp₀ hp₁ h1r0 h1r1 h1s0 h1s1
  · have hcomp : ![0, s, 1] ∘ π = ![s, 1, 0] := by ext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hcomp]; refine abs_det_finThree_ones_rpow_swap02_keepB ![s, 1, 0] ?_
    have hb_eq : ![s, 1, 0] ∘ Equiv.swap 0 2 = ![0, 1, s] := by
      ext k; fin_cases k <;> simp [swap02_val_1]
    rw [hb_eq]; exact abs_det_finThree_ones_rpow_case2 hp₀ hp₁ h1r0 h1r1 hs0 hs1
  · have hcomp : ![0, s, 1] ∘ π = ![1, 0, s] := by ext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hcomp, ← abs_det_finThree_ones_one_sub_right ![0, r, 1] ![1, 0, s]]
    simp_rw [← triExcessPow_one_sub p ![1, 0, s]]
    have hb_eq : (fun k ↦ 1 - ![1, 0, s] k) = ![0, 1, 1 - s] := by ext k; fin_cases k <;> simp
    rw [hb_eq]; exact abs_det_finThree_ones_rpow_case2 hp₀ hp₁ hr0 hr1 h1s0 h1s1
  · have hcomp : ![0, s, 1] ∘ π = ![1, s, 0] := by ext k; fin_cases k <;> simp [h0, h1, h2]
    rw [hcomp, ← abs_det_finThree_ones_one_sub_right ![0, r, 1] ![1, s, 0]]
    simp_rw [← triExcessPow_one_sub p ![1, s, 0]]
    have hb_eq : (fun k ↦ 1 - ![1, s, 0] k) = ![0, 1 - s, 1] := by ext k; fin_cases k <;> simp
    rw [hb_eq]; exact abs_det_finThree_ones_rpow_case1 hp₀ hp₁ hr0 hr1 h1s0 h1s1

private def mkFinThreePerm (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective ![a, b, c] ((Fintype.bijective_iff_injective_and_card ![a, b, c]).mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, rfl⟩)

private lemma exists_sort_finThree (f : Fin 3 → ℝ) :
    ∃ σ : Fin 3 ≃ Fin 3, f (σ 0) ≤ f (σ 1) ∧ f (σ 1) ≤ f (σ 2) := by
  rcases le_total (f 0) (f 1) with h01 | h10
  · rcases le_total (f 1) (f 2) with h12 | h21
    · exact ⟨Equiv.refl (Fin 3), h01, h12⟩
    · rcases le_total (f 0) (f 2) with h02 | h20
      · exact ⟨mkFinThreePerm 0 2 1 (by decide) (by decide) (by decide), h02, h21⟩
      · exact ⟨mkFinThreePerm 2 0 1 (by decide) (by decide) (by decide), h20, h01⟩
  · rcases le_total (f 1) (f 2) with h12 | h21
    · rcases le_total (f 0) (f 2) with h02 | h20
      · exact ⟨mkFinThreePerm 1 0 2 (by decide) (by decide) (by decide), h10, h02⟩
      · exact ⟨mkFinThreePerm 1 2 0 (by decide) (by decide) (by decide), h12, h20⟩
    · exact ⟨mkFinThreePerm 2 1 0 (by decide) (by decide) (by decide), h21, h10⟩

private lemma affine_normalize_finThree {f : Fin 3 → ℝ} (hf : ¬(f 0 = f 1 ∧ f 1 = f 2)) :
    ∃ (α β r : ℝ) (π : Fin 3 ≃ Fin 3),
      0 < α ∧ 0 ≤ r ∧ r ≤ 1 ∧ f = fun i ↦ α * (![0, r, 1] ∘ π) i + β := by
  obtain ⟨σ, h01, h12⟩ := exists_sort_finThree f
  have hlt : f (σ 0) < f (σ 2) := by
    refine lt_of_le_of_ne (h01.trans h12) fun heq ↦ hf ?_
    have hσ : ∀ k : Fin 3, f (σ k) = f (σ 0) := fun k ↦ by
      fin_cases k
      · rfl
      · exact le_antisymm (h12.trans heq.symm.le) h01
      · exact heq.symm
    have hc : ∀ i j : Fin 3, f i = f j := fun i j ↦ by
      obtain ⟨ki, hki⟩ := σ.surjective i; obtain ⟨kj, hkj⟩ := σ.surjective j
      rw [← hki, ← hkj, hσ ki, hσ kj]
    exact ⟨hc 0 1, hc 1 2⟩
  let α := f (σ 2) - f (σ 0); let β := f (σ 0); let r := (f (σ 1) - f (σ 0)) / α
  have hα : 0 < α := sub_pos.mpr hlt
  refine ⟨α, β, r, σ.symm, hα, div_nonneg (sub_nonneg.mpr h01) hα.le,
    (div_le_one hα).mpr (by linarith), funext fun i ↦ ?_⟩
  have hσ_eq : ∀ k : Fin 3, α * ![0, r, 1] k + β = f (σ k) := fun k ↦ by
    fin_cases k <;> [simp [α, β]; (simp [α, β, r]; field_simp [hα.ne']; ring); simp [α, β]]
  simpa [Function.comp_apply] using (hσ_eq (σ.symm i)).symm

/-- Real $3 \times 3$ $p$-power determinant inequality (`eq:desired-ineq-12-claim1`): for
$0 < p < 1$ and any $a, b : \mathrm{Fin}\,3 \to \mathbb{R}$,
$|\det(\mathbf{1}, a, b)|^p \le \sum_{i \ne j} A_i B_j$. -/
theorem abs_det_finThree_ones_rpow_le_sum_triExcess {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (a b : Fin 3 → ℝ) :
    |(Matrix.of ![![1, 1, 1], a, b]).det| ^ p ≤
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, triExcessPow p a i * triExcessPow p b j := by
  by_cases ha : a 0 = a 1 ∧ a 1 = a 2
  · have hdet : (Matrix.of ![![1, 1, 1], a, b]).det = 0 := by
      rw [det_finThree_rows]; simp [ha.1, ha.2]
    rw [hdet, abs_zero, Real.zero_rpow hp₀.ne']
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (triExcessPow_nonneg hp₀.le hp₁.le a i) (triExcessPow_nonneg hp₀.le hp₁.le b j)
  by_cases hb : b 0 = b 1 ∧ b 1 = b 2
  · have hdet : (Matrix.of ![![1, 1, 1], a, b]).det = 0 := by
      rw [det_finThree_rows]; simp [hb.1, hb.2]; ring
    rw [hdet, abs_zero, Real.zero_rpow hp₀.ne']
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (triExcessPow_nonneg hp₀.le hp₁.le a i) (triExcessPow_nonneg hp₀.le hp₁.le b j)
  obtain ⟨α, β, r, σa, hα, hr0, hr1, rfl⟩ := affine_normalize_finThree ha
  obtain ⟨γ, δ, s, σb, hγ, hs0, hs1, rfl⟩ := affine_normalize_finThree hb
  have hlhs : |(Matrix.of ![![1, 1, 1], fun i ↦ α * (![0, r, 1] ∘ σa) i + β,
      fun i ↦ γ * (![0, s, 1] ∘ σb) i + δ]).det| ^ p =
      (α ^ p * γ ^ p) *
        |(Matrix.of ![![1, 1, 1], ![0, r, 1] ∘ σa, ![0, s, 1] ∘ σb]).det| ^ p := by
    rw [abs_det_finThree_ones_affine_left hα.le β, abs_det_finThree_ones_swap,
      abs_det_finThree_ones_affine_left hγ.le δ, abs_det_finThree_ones_swap,
      ← mul_assoc, Real.mul_rpow (mul_nonneg hα.le hγ.le) (abs_nonneg _),
      Real.mul_rpow hα.le hγ.le]
  have hrhs : (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      triExcessPow p (fun i ↦ α * (![0, r, 1] ∘ σa) i + β) i *
        triExcessPow p (fun i ↦ γ * (![0, s, 1] ∘ σb) i + δ) j) =
      (α ^ p * γ ^ p) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        triExcessPow p (![0, r, 1] ∘ σa) i * triExcessPow p (![0, s, 1] ∘ σb) j := by
    simp_rw [triExcessPow_affine p hα.le β, triExcessPow_affine p hγ.le δ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, hrhs]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hγ.le _))
  rw [← abs_det_finThree_ones_comp_equiv (![0, r, 1] ∘ σa) (![0, s, 1] ∘ σb) σa.symm,
    ← sum_triExcessPow_comp_equiv p (![0, r, 1] ∘ σa) (![0, s, 1] ∘ σb) σa.symm]
  have hcomp_a : (![0, r, 1] ∘ σa) ∘ σa.symm = ![0, r, 1] := by ext i; simp [Function.comp_apply]
  have hcomp_b : (![0, s, 1] ∘ σb) ∘ σa.symm = ![0, s, 1] ∘ (σa.symm.trans σb) := rfl
  rw [hcomp_a, hcomp_b]
  exact abs_det_finThree_ones_rpow_normalized hp₀ hp₁ hr0 hr1 hs0 hs1 (σa.symm.trans σb)

private lemma integrable_triExcess_stripIndicator {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (a : Fin 3 → ℝ) (i : Fin 3) :
    Integrable (fun z : ℝ × ℝ ↦ triExcess (fun k ↦ stripIndicator z.1 z.2 (a k)) i)
      (stripMeasure p) := by
  simp only [triExcess_def]
  exact (((integrable_abs_sub_stripIndicator hp₀ hp₁ (a i) (a (i + 1))).add
    (integrable_abs_sub_stripIndicator hp₀ hp₁ (a i) (a (i + 2)))).sub
    (integrable_abs_sub_stripIndicator hp₀ hp₁ (a (i + 1)) (a (i + 2)))).div_const 2

private lemma integral_triExcess_stripIndicator {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (a : Fin 3 → ℝ) (i : Fin 3) :
    (∫ z : ℝ × ℝ, triExcess (fun k ↦ stripIndicator z.1 z.2 (a k)) i ∂(stripMeasure p)) =
      triExcessPow p a i := by
  simp only [triExcess_def, triExcessPow_def]
  have h1 := integrable_abs_sub_stripIndicator hp₀ hp₁ (a i) (a (i + 1))
  have h2 := integrable_abs_sub_stripIndicator hp₀ hp₁ (a i) (a (i + 2))
  have h3 := integrable_abs_sub_stripIndicator hp₀ hp₁ (a (i + 1)) (a (i + 2))
  rw [integral_div]
  have hsub : (∫ z : ℝ × ℝ,
      |stripIndicator z.1 z.2 (a i) - stripIndicator z.1 z.2 (a (i + 1))| +
        |stripIndicator z.1 z.2 (a i) - stripIndicator z.1 z.2 (a (i + 2))| -
        |stripIndicator z.1 z.2 (a (i + 1)) - stripIndicator z.1 z.2 (a (i + 2))|
      ∂(stripMeasure p)) =
      (∫ z : ℝ × ℝ, |stripIndicator z.1 z.2 (a i) - stripIndicator z.1 z.2 (a (i + 1))| +
        |stripIndicator z.1 z.2 (a i) - stripIndicator z.1 z.2 (a (i + 2))| ∂(stripMeasure p)) -
      (∫ z : ℝ × ℝ, |stripIndicator z.1 z.2 (a (i + 1)) - stripIndicator z.1 z.2 (a (i + 2))|
        ∂(stripMeasure p)) := integral_sub (h1.add h2) h3
  have hadd : (∫ z : ℝ × ℝ,
      |stripIndicator z.1 z.2 (a i) - stripIndicator z.1 z.2 (a (i + 1))| +
        |stripIndicator z.1 z.2 (a i) - stripIndicator z.1 z.2 (a (i + 2))| ∂(stripMeasure p)) =
      (∫ z : ℝ × ℝ, |stripIndicator z.1 z.2 (a i) - stripIndicator z.1 z.2 (a (i + 1))|
        ∂(stripMeasure p)) +
      (∫ z : ℝ × ℝ, |stripIndicator z.1 z.2 (a i) - stripIndicator z.1 z.2 (a (i + 2))|
        ∂(stripMeasure p)) := integral_add h1 h2
  rw [hsub, hadd,
    ← rpow_abs_sub_eq_integral_stripMeasure hp₀ hp₁ (a i) (a (i + 1)),
    ← rpow_abs_sub_eq_integral_stripMeasure hp₀ hp₁ (a i) (a (i + 2)),
    ← rpow_abs_sub_eq_integral_stripMeasure hp₀ hp₁ (a (i + 1)) (a (i + 2))]

private lemma abs_det_finThree_ones_stripIndicator_eq (z : (ℝ × ℝ) × (ℝ × ℝ)) (a b : Fin 3 → ℝ) :
    |(Matrix.of ![![1, 1, 1], fun i ↦ stripIndicator z.1.1 z.1.2 (a i),
      fun i ↦ stripIndicator z.2.1 z.2.2 (b i)]).det| =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        triExcess (fun k ↦ stripIndicator z.1.1 z.1.2 (a k)) i *
          triExcess (fun k ↦ stripIndicator z.2.1 z.2.2 (b k)) j :=
  abs_det_finThree_ones_eq_sum_triExcess
    (fun i ↦ stripIndicator_zero_or_one z.1.1 z.1.2 (a i))
    (fun i ↦ stripIndicator_zero_or_one z.2.1 z.2.2 (b i))

/-- Integrability of the $3 \times 3$ strip-indicator absolute determinant under
$\mu_p \otimes \mu_p$ for $0 < p < 1$. -/
theorem integrable_abs_det_finThree_ones_stripIndicator {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (a b : Fin 3 → ℝ) :
    Integrable
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
        |(Matrix.of ![![1, 1, 1], fun i ↦ stripIndicator z.1.1 z.1.2 (a i),
          fun i ↦ stripIndicator z.2.1 z.2.2 (b i)]).det|)
      ((stripMeasure p).prod (stripMeasure p)) :=
  (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum (Finset.univ.erase i) fun j _ ↦
      (integrable_triExcess_stripIndicator hp₀ hp₁ a i).mul_prod
        (integrable_triExcess_stripIndicator hp₀ hp₁ b j)).congr
    (ae_of_all _ fun z ↦ (abs_det_finThree_ones_stripIndicator_eq z a b).symm)

/-- Lemma `lem:desired-ineq-12`: for $0 < p < 1$ and $a, b : \mathrm{Fin}\,3 \to \mathbb{R}$,
$|\det(\mathbf{1}, a, b)|^p \le \iint |\det(\mathbf{1}, 1_{[s, s+t]}(a),
1_{[\sigma, \sigma+\tau]}(b))|\,d\mu_p(s, t)\,d\mu_p(\sigma, \tau)$. -/
theorem abs_det_finThree_ones_rpow_le_integral_stripMeasure {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (a b : Fin 3 → ℝ) :
    |(Matrix.of ![![1, 1, 1], a, b]).det| ^ p ≤
      ∫ z : (ℝ × ℝ) × (ℝ × ℝ),
        |(Matrix.of ![![1, 1, 1], fun i ↦ stripIndicator z.1.1 z.1.2 (a i),
          fun i ↦ stripIndicator z.2.1 z.2.2 (b i)]).det|
        ∂((stripMeasure p).prod (stripMeasure p)) := by
  have hcongr :
      (∫ z : (ℝ × ℝ) × (ℝ × ℝ),
        |(Matrix.of ![![1, 1, 1], fun i ↦ stripIndicator z.1.1 z.1.2 (a i),
          fun i ↦ stripIndicator z.2.1 z.2.2 (b i)]).det|
        ∂((stripMeasure p).prod (stripMeasure p))) =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, triExcessPow p a i * triExcessPow p b j := by
    rw [integral_congr_ae (ae_of_all _ fun z ↦ abs_det_finThree_ones_stripIndicator_eq z a b),
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum (Finset.univ.erase i) fun j _ ↦
          (integrable_triExcess_stripIndicator hp₀ hp₁ a i).mul_prod
            (integrable_triExcess_stripIndicator hp₀ hp₁ b j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum (Finset.univ.erase i) fun j _ ↦
      (integrable_triExcess_stripIndicator hp₀ hp₁ a i).mul_prod
        (integrable_triExcess_stripIndicator hp₀ hp₁ b j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_prod_mul
      (f := fun u : ℝ × ℝ ↦ triExcess (fun k ↦ stripIndicator u.1 u.2 (a k)) i)
      (g := fun v : ℝ × ℝ ↦ triExcess (fun k ↦ stripIndicator v.1 v.2 (b k)) j),
      integral_triExcess_stripIndicator hp₀ hp₁ a i,
      integral_triExcess_stripIndicator hp₀ hp₁ b j]
  rw [hcongr]
  exact abs_det_finThree_ones_rpow_le_sum_triExcess hp₀ hp₁ a b

end PowerDeterminantInequality

section BinaryWeightedDeterminantOne

private def binTag {N : ℕ} (c d : Fin N → ℝ) (i : Fin N) : Fin 4 :=
  if c i = 0 then (if d i = 0 then 0 else 1) else (if d i = 0 then 2 else 3)

private def cValReal : Fin 4 → ℝ := ![0, 0, 1, 1]
private def dValReal : Fin 4 → ℝ := ![0, 1, 0, 1]
private def cValInt : Fin 4 → ℤ := ![0, 0, 1, 1]
private def dValInt : Fin 4 → ℤ := ![0, 1, 0, 1]

private lemma cd_eq_val_of_bin {N : ℕ} (c d : Fin N → ℝ)
    (hc : ∀ i, c i = 0 ∨ c i = 1) (hd : ∀ i, d i = 0 ∨ d i = 1) (i : Fin N) :
    c i = cValReal (binTag c d i) ∧ d i = dValReal (binTag c d i) := by
  rcases hc i with hci | hci <;> rcases hd i with hdi | hdi <;>
    simp [binTag, cValReal, dValReal, hci, hdi]

private lemma det3_cVal_dVal (r0 r1 r2 : Fin 4) :
    |(Matrix.of ![![1, 1, 1], ![cValReal r0, cValReal r1, cValReal r2],
      ![dValReal r0, dValReal r1, dValReal r2]]).det| =
      if r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 then (1 : ℝ) else 0 := by
  have hdetInt : ∀ a b e : Fin 4,
      |(cValInt b * dValInt e - cValInt e * dValInt b) -
        (cValInt a * dValInt e - cValInt e * dValInt a) +
        (cValInt a * dValInt b - cValInt b * dValInt a)| =
        if a ≠ b ∧ a ≠ e ∧ b ≠ e then (1 : ℤ) else 0 := by decide
  have hcast : ∀ r : Fin 4, cValReal r = ((cValInt r : ℤ) : ℝ) ∧
      dValReal r = ((dValInt r : ℤ) : ℝ) := fun r ↦ by
    fin_cases r <;> simp [cValReal, dValReal, cValInt, dValInt]
  have hspec := congrArg (fun z : ℤ ↦ (z : ℝ)) (hdetInt r0 r1 r2)
  rw [Int.cast_abs] at hspec
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, ← (hcast r0).1, ← (hcast r0).2,
    ← (hcast r1).1, ← (hcast r1).2, ← (hcast r2).1, ← (hcast r2).2] at hspec
  have hdet_eq : (Matrix.of ![![1, 1, 1], ![cValReal r0, cValReal r1, cValReal r2],
      ![dValReal r0, dValReal r1, dValReal r2]]).det =
      (cValReal r1 * dValReal r2 - cValReal r2 * dValReal r1) -
      (cValReal r0 * dValReal r2 - cValReal r2 * dValReal r0) +
      (cValReal r0 * dValReal r1 - cValReal r1 * dValReal r0) := by
    rw [det_finThree_rows]; simp; ring
  rw [hdet_eq, hspec]; split_ifs <;> simp

private lemma two_minor_sum_eq_double {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : Fin N → ℝ) :
    2 * (∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      if hP : P.card = 2 then
        |(Matrix.of (fun r (s : Fin 2) ↦
          let k := P.orderEmbOfFin hP s; ![w k, w k * c k] r)).det| else 0) =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * |c i - c j| := by
  have hpairs : (∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      if hP : P.card = 2 then
        |(Matrix.of (fun r (s : Fin 2) ↦
          let k := P.orderEmbOfFin hP s; ![w k, w k * c k] r)).det| else 0) =
      ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag.filter (fun ij ↦ ij.1 < ij.2),
        w ij.1 * w ij.2 * |c ij.1 - c ij.2| := by
    refine (Finset.sum_nbij (fun ij : Fin N × Fin N ↦ ({ij.1, ij.2} : Finset (Fin N)))
      (fun ij hij ↦ by
        simp only [Finset.mem_filter, Finset.mem_offDiag] at hij
        exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair hij.2.ne⟩))
      (fun ij₁ hij₁ ij₂ hij₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hij₁ hij₂
        obtain ⟨ha, hb⟩ := pairFin_inj hij₁.2 hij₂.2 heq; exact Prod.ext ha hb)
      (fun M hM ↦ by
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at hM
        let emb := M.orderEmbOfFin hM.2
        have hlt : emb 0 < emb 1 := emb.strictMono (by decide : (0 : Fin 2) < 1)
        refine ⟨(emb 0, emb 1), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, hlt.ne⟩, hlt⟩),
          Finset.eq_of_subset_of_card_le (Finset.insert_subset (M.orderEmbOfFin_mem hM.2 0)
            (Finset.singleton_subset_iff.mpr (M.orderEmbOfFin_mem hM.2 1)))
            (by rw [hM.2, Finset.card_pair hlt.ne])⟩)
      (fun ij hij ↦ by
        simp only [Finset.mem_filter, Finset.mem_offDiag] at hij
        have hcard : ({ij.1, ij.2} : Finset (Fin N)).card = 2 := Finset.card_pair hij.2.ne
        rw [dite_eq_left_of_eq_true (eq_true hcard)]
        have hemb := orderEmbOfFin_pair hij.2 hcard
        have h0 : ({ij.1, ij.2} : Finset (Fin N)).orderEmbOfFin hcard 0 = ij.1 := by
          rw [hemb]; rfl
        have h1 : ({ij.1, ij.2} : Finset (Fin N)).orderEmbOfFin hcard 1 = ij.2 := by
          rw [hemb]; rfl
        rw [Matrix.det_fin_two]; dsimp only [Matrix.of_apply]; rw [h0, h1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hdet : w ij.1 * (w ij.2 * c ij.2) - w ij.2 * (w ij.1 * c ij.1) =
            -(w ij.1 * w ij.2 * (c ij.1 - c ij.2)) := by ring
        rw [hdet, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (hw ij.1) (hw ij.2))])).symm
  rw [hpairs, ← Finset.sum_product',
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
      (fun ij : Fin N × Fin N ↦ ij.1 = ij.2)]
  have hdiag : (∑ ij ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin N × Fin N ↦ ij.1 = ij.2),
      w ij.1 * w ij.2 * |c ij.1 - c ij.2|) = 0 :=
    Finset.sum_eq_zero fun ij hij ↦ by
      rw [(Finset.mem_filter.mp hij).2, sub_self, abs_zero, mul_zero]
  rw [hdiag, zero_add,
    show (Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin N × Fin N ↦ ¬ij.1 = ij.2) =
        (Finset.univ : Finset (Fin N)).offDiag by
      ext ij; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_univ, true_and],
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N)).offDiag
      (fun ij ↦ ij.1 < ij.2)]
  have hswap : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag.filter (fun ij ↦ ¬ij.1 < ij.2),
      w ij.1 * w ij.2 * |c ij.1 - c ij.2|) =
      ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag.filter (fun ij ↦ ij.1 < ij.2),
        w ij.1 * w ij.2 * |c ij.1 - c ij.2| :=
    Finset.sum_nbij Prod.swap
      (fun ij hij ↦ by
        simp only [Finset.mem_filter, Finset.mem_offDiag, not_lt] at hij
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, hij.1.2.2.symm⟩,
          lt_of_le_of_ne hij.2 hij.1.2.2.symm⟩))
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ij hij ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hij
        exact ⟨(ij.2, ij.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij.1.2.2.symm⟩,
            not_lt.mpr hij.2.le⟩), rfl⟩)
      (fun _ _ ↦ by simp [mul_comm, abs_sub_comm])
  rw [hswap, two_mul]

private lemma three_minor_term_perm {N : ℕ} (w c d : Fin N → ℝ)
    (v : Fin 3 → Fin N) (σ : Fin 3 ≃ Fin 3) :
    w (v (σ 0)) * w (v (σ 1)) * w (v (σ 2)) *
        |(Matrix.of ![![1, 1, 1], ![c (v (σ 0)), c (v (σ 1)), c (v (σ 2))],
          ![d (v (σ 0)), d (v (σ 1)), d (v (σ 2))]]).det| =
      w (v 0) * w (v 1) * w (v 2) *
        |(Matrix.of ![![1, 1, 1], ![c (v 0), c (v 1), c (v 2)],
          ![d (v 0), d (v 1), d (v 2)]]).det| := by
  have hw_eq : w (v (σ 0)) * w (v (σ 1)) * w (v (σ 2)) = w (v 0) * w (v 1) * w (v 2) := by
    have hp := Equiv.prod_comp σ (fun r : Fin 3 ↦ w (v r))
    simpa only [Fin.prod_univ_three] using hp
  have hc_eval : ∀ k : Fin 3, ![c (v 0), c (v 1), c (v 2)] k = c (v k) := fun k ↦ by
    fin_cases k <;> rfl
  have hd_eval : ∀ k : Fin 3, ![d (v 0), d (v 1), d (v 2)] k = d (v k) := fun k ↦ by
    fin_cases k <;> rfl
  have hc_eq : ![c (v (σ 0)), c (v (σ 1)), c (v (σ 2))] =
      ![c (v 0), c (v 1), c (v 2)] ∘ σ := by
    ext r; fin_cases r <;> exact (hc_eval (σ _)).symm
  have hd_eq : ![d (v (σ 0)), d (v (σ 1)), d (v (σ 2))] =
      ![d (v 0), d (v 1), d (v 2)] ∘ σ := by
    ext r; fin_cases r <;> exact (hd_eval (σ _)).symm
  rw [hw_eq, hc_eq, hd_eq, abs_det_finThree_ones_comp_equiv]

private lemma three_minor_sum_eq_six {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c d : Fin N → ℝ) :
    6 * (∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
      if hM : M.card = 3 then
        |(Matrix.of (fun r (s : Fin 3) ↦
          let k := M.orderEmbOfFin hM s; ![w k, w k * c k, w k * d k] r)).det| else 0) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, w i * w j * w k *
        |(Matrix.of ![![1, 1, 1], ![c i, c j, c k], ![d i, d j, d k]]).det| := by
  let g : Fin N → Fin N → Fin N → ℝ := fun i j k ↦
    w i * w j * w k * |(Matrix.of ![![1, 1, 1], ![c i, c j, c k], ![d i, d j, d k]]).det|
  have hg_zero : ∀ i j k : Fin N, i = j ∨ i = k ∨ j = k → g i j k = 0 := fun i j k h ↦ by
    have hdet : (Matrix.of ![![1, 1, 1], ![c i, c j, c k], ![d i, d j, d k]]).det = 0 := by
      rcases h with rfl | rfl | rfl <;> (rw [det_finThree_rows]; simp)
    simp [g, hdet]
  let S3 := (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
    (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hsum_univ : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, g i j k) =
      ∑ t ∈ S3, g t.1 t.2.1 t.2.2 := by
    have hp : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, g i j k) =
        ∑ t : Fin N × Fin N × Fin N, g t.1 t.2.1 t.2.2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦
        (Fintype.sum_prod_type (fun p : Fin N × Fin N ↦ g i p.1 p.2)).symm
    rw [hp, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin N × Fin N × Fin N ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)]
    have hz : (∑ t ∈ Finset.univ.filter
        (fun t : Fin N × Fin N × Fin N ↦ ¬(t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)),
        g t.1 t.2.1 t.2.2) = 0 := Finset.sum_eq_zero fun t ht ↦ by
      have hnot := (Finset.mem_filter.mp ht).2; push Not at hnot; exact hg_zero _ _ _ (by tauto)
    rw [hz, add_zero]
  rw [hsum_univ]
  have hmaps : ∀ t ∈ S3, ({t.1, t.2.1, t.2.2} : Finset (Fin N)) ∈
      (Finset.univ : Finset (Fin N)).powersetCard 3 := fun t ht ↦ by
    simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem, Finset.card_pair ht.2.2]; simp [ht.1, ht.2.1]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun t ↦ g t.1 t.2.1 t.2.2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hcard : M.card = 3 := (Finset.mem_powersetCard.mp hM).2
  rw [dite_eq_left_of_eq_true (eq_true hcard)]
  let emb := M.orderEmbOfFin hcard
  have himg : Finset.univ.image emb = M := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun r _ ↦ M.orderEmbOfFin_mem hcard r)
    (by rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin, hcard])
  have hfib : (∑ t ∈ S3.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin N)) = M),
      g t.1 t.2.1 t.2.2) =
      ∑ _σ ∈ (Finset.univ : Finset (Fin 3 ≃ Fin 3)), g (emb 0) (emb 1) (emb 2) := by
    refine (Finset.sum_nbij (fun σ : Fin 3 ≃ Fin 3 ↦ (emb (σ 0), emb (σ 1), emb (σ 2)))
      (fun σ _ ↦ by
        have h01 : emb (σ 0) ≠ emb (σ 1) := emb.injective.ne (σ.injective.ne (by decide))
        have h02 : emb (σ 0) ≠ emb (σ 2) := emb.injective.ne (σ.injective.ne (by decide))
        have h12 : emb (σ 1) ≠ emb (σ 2) := emb.injective.ne (σ.injective.ne (by decide))
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h01, h02, h12⟩, Finset.eq_of_subset_of_card_le ?_ ?_⟩)
        · exact Finset.insert_subset (M.orderEmbOfFin_mem hcard _)
            (Finset.insert_subset (M.orderEmbOfFin_mem hcard _)
              (Finset.singleton_subset_iff.mpr (M.orderEmbOfFin_mem hcard _)))
        · rw [hcard, Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02])
      (fun σ₁ _ σ₂ _ heq ↦ by
        ext r; fin_cases r
        · exact congrArg Fin.val (emb.injective (congrArg Prod.fst heq))
        · exact congrArg Fin.val (emb.injective (congrArg (fun p ↦ p.2.1) heq))
        · exact congrArg Fin.val (emb.injective (congrArg (fun p ↦ p.2.2) heq)))
      (fun t ht ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, S3, Finset.mem_univ, true_and] at ht
        obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (himg ▸ ht.2 ▸ Finset.mem_insert_self t.1 _)
        obtain ⟨r1, _, hr1⟩ := Finset.mem_image.mp
          (himg ▸ ht.2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self t.2.1 _))
        obtain ⟨r2, _, hr2⟩ := Finset.mem_image.mp
          (himg ▸ ht.2 ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self t.2.2)))
        refine ⟨mkFinThreePerm r0 r1 r2 (fun h ↦ ht.1.1 (hr0 ▸ hr1 ▸ h ▸ rfl))
          (fun h ↦ ht.1.2.1 (hr0 ▸ hr2 ▸ h ▸ rfl))
          (fun h ↦ ht.1.2.2 (hr1 ▸ hr2 ▸ h ▸ rfl)), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simpa [mkFinThreePerm] using ‹_›)
      (fun σ _ ↦ (three_minor_term_perm w c d (fun s ↦ emb s) σ).symm)).symm
  rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Equiv.refl (Fin 3)),
    Fintype.card_fin]
  have hsix : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have hg_det : g (emb 0) (emb 1) (emb 2) =
      |(Matrix.of (fun r (s : Fin 3) ↦ ![w (emb s), w (emb s) * c (emb s),
        w (emb s) * d (emb s)] r)).det| := by
    have hfac : (Matrix.of (fun r (s : Fin 3) ↦
        ![w (emb s), w (emb s) * c (emb s), w (emb s) * d (emb s)] r)).det =
        w (emb 0) * w (emb 1) * w (emb 2) *
          (Matrix.of ![![1, 1, 1], ![c (emb 0), c (emb 1), c (emb 2)],
            ![d (emb 0), d (emb 1), d (emb 2)]]).det := by
      rw [Matrix.det_fin_three, det_finThree_rows]; simp; ring
    rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _))]
  rw [nsmul_eq_mul, hsix, ← hg_det]

private lemma two_minor_bucket_eval {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c d u : Fin N → ℝ) (uVal : Fin 4 → ℝ) (hu : ∀ i, u i = uVal (binTag c d i)) :
    2 * (∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      if hP : P.card = 2 then
        |(Matrix.of (fun r (s : Fin 2) ↦
          let k := P.orderEmbOfFin hP s; ![w k, w k * u k] r)).det| else 0) =
      ∑ r0 : Fin 4, ∑ r1 : Fin 4, |uVal r0 - uVal r1| *
        (∑ i ∈ Finset.univ with binTag c d i = r0, w i) *
        (∑ j ∈ Finset.univ with binTag c d j = r1, w j) := by
  rw [two_minor_sum_eq_double w hw u]
  symm
  calc (∑ r0 : Fin 4, ∑ r1 : Fin 4, |uVal r0 - uVal r1| *
        (∑ i ∈ Finset.univ with binTag c d i = r0, w i) *
        (∑ j ∈ Finset.univ with binTag c d j = r1, w j))
      = ∑ r0 : Fin 4, ∑ r1 : Fin 4,
          ∑ i ∈ Finset.univ with binTag c d i = r0,
          ∑ j ∈ Finset.univ with binTag c d j = r1, w i * w j * |u i - u j| := by
        refine Finset.sum_congr rfl fun r0 _ ↦ Finset.sum_congr rfl fun r1 _ ↦ ?_
        have hstep : |uVal r0 - uVal r1| * (∑ i ∈ Finset.univ with binTag c d i = r0, w i) *
              (∑ j ∈ Finset.univ with binTag c d j = r1, w j) =
            ∑ i ∈ Finset.univ with binTag c d i = r0,
              ∑ j ∈ Finset.univ with binTag c d j = r1, |uVal r0 - uVal r1| * w i * w j := by
          rw [Finset.mul_sum (s := Finset.univ.filter (fun i ↦ binTag c d i = r0))]
          rw [Finset.sum_mul (s := Finset.univ.filter (fun i ↦ binTag c d i = r0))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
        rw [hstep]
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hu i, hu j, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]; ring
    _ = ∑ r0 : Fin 4, ∑ i ∈ Finset.univ with binTag c d i = r0,
          ∑ r1 : Fin 4, ∑ j ∈ Finset.univ with binTag c d j = r1, w i * w j * |u i - u j| :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r0 : Fin 4, ∑ i ∈ Finset.univ with binTag c d i = r0,
          ∑ j : Fin N, w i * w j * |u i - u j| :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_fiberwise Finset.univ (binTag c d) _
    _ = ∑ i : Fin N, ∑ j : Fin N, w i * w j * |u i - u j| :=
        Finset.sum_fiberwise Finset.univ (binTag c d) _

private lemma three_minor_bucket_eval {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c d : Fin N → ℝ) (hc : ∀ i, c i = 0 ∨ c i = 1) (hd : ∀ i, d i = 0 ∨ d i = 1) :
    6 * (∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
      if hM : M.card = 3 then
        |(Matrix.of (fun r (s : Fin 3) ↦
          let k := M.orderEmbOfFin hM s; ![w k, w k * c k, w k * d k] r)).det| else 0) =
      ∑ r0 : Fin 4, ∑ r1 : Fin 4, ∑ r2 : Fin 4,
        (if r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 then (1 : ℝ) else 0) *
          (∑ i ∈ Finset.univ with binTag c d i = r0, w i) *
          (∑ j ∈ Finset.univ with binTag c d j = r1, w j) *
          (∑ k ∈ Finset.univ with binTag c d k = r2, w k) := by
  have hcd := cd_eq_val_of_bin c d hc hd
  rw [three_minor_sum_eq_six w hw c d]; symm
  let f : Fin N → Fin N → Fin N → ℝ := fun i j k ↦
    w i * w j * w k * |(Matrix.of ![![1, 1, 1], ![c i, c j, c k], ![d i, d j, d k]]).det|
  calc (∑ r0 : Fin 4, ∑ r1 : Fin 4, ∑ r2 : Fin 4,
        (if r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 then (1 : ℝ) else 0) *
          (∑ i ∈ Finset.univ with binTag c d i = r0, w i) *
          (∑ j ∈ Finset.univ with binTag c d j = r1, w j) *
          (∑ k ∈ Finset.univ with binTag c d k = r2, w k))
      = ∑ r0 : Fin 4, ∑ r1 : Fin 4, ∑ r2 : Fin 4,
          ∑ i ∈ Finset.univ with binTag c d i = r0,
          ∑ j ∈ Finset.univ with binTag c d j = r1,
          ∑ k ∈ Finset.univ with binTag c d k = r2, f i j k := by
        refine Finset.sum_congr rfl fun r0 _ ↦ Finset.sum_congr rfl fun r1 _ ↦
          Finset.sum_congr rfl fun r2 _ ↦ ?_
        let α := if r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 then (1 : ℝ) else 0
        have hstep : α * (∑ i ∈ Finset.univ with binTag c d i = r0, w i) *
              (∑ j ∈ Finset.univ with binTag c d j = r1, w j) *
              (∑ k ∈ Finset.univ with binTag c d k = r2, w k) =
            ∑ i ∈ Finset.univ with binTag c d i = r0,
              ∑ j ∈ Finset.univ with binTag c d j = r1,
              ∑ k ∈ Finset.univ with binTag c d k = r2, α * w i * w j * w k := by
          rw [Finset.mul_sum (s := Finset.univ.filter (fun i ↦ binTag c d i = r0)),
            Finset.sum_mul (s := Finset.univ.filter (fun i ↦ binTag c d i = r0)),
            Finset.sum_mul (s := Finset.univ.filter (fun i ↦ binTag c d i = r0))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum (s := Finset.univ.filter (fun j ↦ binTag c d j = r1)),
            Finset.sum_mul (s := Finset.univ.filter (fun j ↦ binTag c d j = r1))]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
        rw [hstep]
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
          Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [f, α]
        rw [(hcd i).1, (hcd i).2, (hcd j).1, (hcd j).2, (hcd k).1, (hcd k).2,
          (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,
          (Finset.mem_filter.mp hk).2, det3_cVal_dVal]; ring
    _ = ∑ r0 : Fin 4, ∑ r1 : Fin 4, ∑ i ∈ Finset.univ with binTag c d i = r0,
          ∑ j ∈ Finset.univ with binTag c d j = r1, ∑ k : Fin N, f i j k := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_fiberwise Finset.univ (binTag c d) _
    _ = ∑ r0 : Fin 4, ∑ i ∈ Finset.univ with binTag c d i = r0,
          ∑ j : Fin N, ∑ k : Fin N, f i j k := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_fiberwise Finset.univ (binTag c d) _
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, f i j k :=
        Finset.sum_fiberwise Finset.univ (binTag c d) _

/-- Self-contained weighted $\{0, 1\}$ $p = 1$ minor inequality (Section 3.3, L1785–1795):
for any nonnegative weights $w_i \ge 0$ and binary coordinates $c_i, d_i \in \{0, 1\}$,
$(\sum_i w_i) \sum_{i < j < k} |\det((w_i, w_i c_i, w_i d_i), \dots)| \le
\left(\sum_{i < j} |\det((w_i, w_i c_i), (w_j, w_j c_j))|\right)
\left(\sum_{i < j} |\det((w_i, w_i d_i), (w_j, w_j d_j))|\right)$. -/
theorem binary_weighted_det_ineq_one {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c d : Fin N → ℝ) (hc : ∀ i, c i = 0 ∨ c i = 1) (hd : ∀ i, d i = 0 ∨ d i = 1) :
    (∑ i : Fin N, w i) *
      (∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
        if hM : M.card = 3 then
          |(Matrix.of (fun r (s : Fin 3) ↦
            let k := M.orderEmbOfFin hM s; ![w k, w k * c k, w k * d k] r)).det| else 0) ≤
    (∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      if hP : P.card = 2 then
        |(Matrix.of (fun r (s : Fin 2) ↦
          let k := P.orderEmbOfFin hP s; ![w k, w k * c k] r)).det| else 0) *
    (∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      if hP : P.card = 2 then
        |(Matrix.of (fun r (s : Fin 2) ↦
          let k := P.orderEmbOfFin hP s; ![w k, w k * d k] r)).det| else 0) := by
  let W : Fin 4 → ℝ := fun r ↦ ∑ i ∈ Finset.univ with binTag c d i = r, w i
  have hsum_w : (∑ i : Fin N, w i) = W 0 + W 1 + W 2 + W 3 := by
    rw [← Finset.sum_fiberwise Finset.univ (binTag c d) w, Fin.sum_univ_four]
  have hcd := cd_eq_val_of_bin c d hc hd
  have hc_sum : (∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      if hP : P.card = 2 then |(Matrix.of (fun r (s : Fin 2) ↦
        let k := P.orderEmbOfFin hP s; ![w k, w k * c k] r)).det| else 0) =
      (W 0 + W 1) * (W 2 + W 3) := by
    have h2 := two_minor_bucket_eval w hw c d c cValReal (fun i ↦ (hcd i).1)
    change 2 * _ = ∑ r0 : Fin 4, ∑ r1 : Fin 4, |cValReal r0 - cValReal r1| * W r0 * W r1 at h2
    simp only [Fin.sum_univ_four, cValReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at h2
    norm_num at h2; linarith
  have hd_sum : (∑ P ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      if hP : P.card = 2 then |(Matrix.of (fun r (s : Fin 2) ↦
        let k := P.orderEmbOfFin hP s; ![w k, w k * d k] r)).det| else 0) =
      (W 0 + W 2) * (W 1 + W 3) := by
    have h2 := two_minor_bucket_eval w hw c d d dValReal (fun i ↦ (hcd i).2)
    change 2 * _ = ∑ r0 : Fin 4, ∑ r1 : Fin 4, |dValReal r0 - dValReal r1| * W r0 * W r1 at h2
    simp only [Fin.sum_univ_four, dValReal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at h2
    norm_num at h2; linarith
  have hlhs_3 : (∑ M ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
      if hM : M.card = 3 then |(Matrix.of (fun r (s : Fin 3) ↦
        let k := M.orderEmbOfFin hM s; ![w k, w k * c k, w k * d k] r)).det| else 0) =
      W 0 * W 1 * W 2 + W 0 * W 1 * W 3 + W 0 * W 2 * W 3 + W 1 * W 2 * W 3 := by
    have h6 := three_minor_bucket_eval w hw c d hc hd
    change 6 * _ = ∑ r0 : Fin 4, ∑ r1 : Fin 4, ∑ r2 : Fin 4,
      (if r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 then (1 : ℝ) else 0) * W r0 * W r1 * W r2 at h6
    simp only [Fin.sum_univ_four] at h6; norm_num at h6; linarith
  rw [hsum_w, hlhs_3, hc_sum, hd_sum]
  have hid : (W 0 + W 1) * (W 2 + W 3) * ((W 0 + W 2) * (W 1 + W 3)) -
      (W 0 + W 1 + W 2 + W 3) *
        (W 0 * W 1 * W 2 + W 0 * W 1 * W 3 + W 0 * W 2 * W 3 + W 1 * W 2 * W 3) =
      (W 0 * W 3 - W 1 * W 2) ^ 2 := by ring
  linarith [sq_nonneg (W 0 * W 3 - W 1 * W 2)]

end BinaryWeightedDeterminantOne

end Papers.arxiv_2608_24081
