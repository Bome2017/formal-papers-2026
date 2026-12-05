module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.PtolemaicNegativeType
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ptolemaic Inversion, Coefficient Transport, and Support Reduction

This module formalizes Ptolemaic metric inversion, the local potential, quadratic-form covariant
coefficient transport, and the sign-pattern support reduction theorems from Eren Ercan,
"Ptolemaic negative type and the values q(6) and q(7)" (`arXiv:2608.20606`):

## Main declarations
- `ptolemy_inversion_isPtolemaic`: metric inversion preserves `Metric.IsPtolemaic`
  (`lem:ptolemy-inversion`).
- `localPotential`, `negTypeForm_eq_sum_localPotential`,
  `exists_pos_mul_localPotential_of_negTypeForm_pos`: local potential (`\eqref{eq:potential}`) and
  quadratic-form decomposition (`\eqref{eq:potential-sum}`).
- `coeffTransport`, `sum_coeffTransport_eq_zero`, `negTypeForm_inversion_coeffTransport`,
  `negTypeFormSelf_ptolemyInversion_coeffTransport`, `coeffTransport_sign_reversed`,
  `localPotential_coeffTransport_self`, `localPotential_coeffTransport_ne`,
  `coeffTransport_involutive`: coefficient transport (`thm:transport`,
  `\eqref{eq:transport}`--`\eqref{eq:transport-involution}`).
- `posCount`, `negCount`, `HasSignPatternNegType`, `HasCardSignPatternNegType`,
  `IsInversionClosed`, `IsSnowflakeClosed`, `isInversionClosed_isPtolemaic`,
  `isSnowflakeClosed_isPtolemaic`: sign-pattern predicates and closure properties.
- `neighbor_reduction`, `neighbor_reduction_card`, `balanced_reduction`,
  `balanced_reduction_card`, `supportExp`, `support_minimum_principle`,
  `ptolemaic_balanced_redundant`, `parity_support_reduction`: support reduction
  (`thm:neighbor-reduction`--`cor:parity-support`, `\eqref{eq:support-minimum-principle}`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

open scoped ENNReal

/-! ### Ptolemaic inversion (`lem:ptolemy-inversion`) -/

/-- Metric inversion of a Ptolemaic metric space at `p` is Ptolemaic (`lem:ptolemy-inversion`). -/
theorem ptolemy_inversion_isPtolemaic {X : Type*} [MetricSpace X] [Metric.IsPtolemaic X]
    (p : X) : Metric.IsPtolemaic (Metric.PtolemyInversion X p) :=
  inferInstance

/-! ### Local potential (`\eqref{eq:potential}`, `\eqref{eq:potential-sum}`) -/

/-- The local potential `Φ_c(x) = ∑ y, c y * d x y ^ q` (`\eqref{eq:potential}`). -/
noncomputable def localPotential {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ)
    (c : X → ℝ) (x : X) : ℝ :=
  ∑ y : X, c y * d x y ^ q

/-- Definitional unfolding of `localPotential`. -/
theorem localPotential_def {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ)
    (c : X → ℝ) (x : X) : localPotential d q c x = ∑ y : X, c y * d x y ^ q := by rfl

/-- Evaluating `localPotential` at zero weights yields `0`. -/
@[simp, grind =]
theorem localPotential_zero {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ) (x : X) :
    localPotential d q 0 x = 0 := by simp [localPotential_def]

/-- Negating the weight vector negates `localPotential`. -/
@[simp, grind =]
theorem localPotential_neg {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ)
    (c : X → ℝ) (x : X) : localPotential d q (-c) x = -localPotential d q c x := by
  simp [localPotential_def, Finset.sum_neg_distrib]

/-- Decomposition of `Metric.negTypeForm` via `localPotential` (`\eqref{eq:potential-sum}`). -/
theorem negTypeForm_eq_sum_localPotential {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ)
    (c : X → ℝ) : Metric.negTypeForm d q id c = ∑ x : X, c x * localPotential d q c x := by
  simp only [Metric.negTypeForm_def, id_eq, localPotential_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Decomposition of `Metric.negTypeFormSelf` via `localPotential`. -/
theorem negTypeFormSelf_eq_sum_localPotential (X : Type*) [PseudoMetricSpace X] [Fintype X]
    (q : ℝ) (c : X → ℝ) :
    Metric.negTypeFormSelf X q c = ∑ x : X, c x * localPotential dist q c x := by
  rw [Metric.negTypeFormSelf_eq_negTypeForm, negTypeForm_eq_sum_localPotential]

/-- If `Metric.negTypeForm d q id c > 0`, some point `p` has `0 < c p * localPotential d q c p`. -/
theorem exists_pos_mul_localPotential_of_negTypeForm_pos {X : Type*} [Fintype X]
    {d : X → X → ℝ} {q : ℝ} {c : X → ℝ} (hpos : 0 < Metric.negTypeForm d q id c) :
    ∃ p : X, 0 < c p * localPotential d q c p := by
  by_contra h; push Not at h
  have hle : Metric.negTypeForm d q id c ≤ 0 := by
    rw [negTypeForm_eq_sum_localPotential]; exact Finset.sum_nonpos fun x _ ↦ h x
  linarith

/-- If `Metric.negTypeFormSelf X q c > 0`, some `p` has `0 < c p * localPotential dist q c p`. -/
theorem exists_pos_mul_localPotential_of_negTypeFormSelf_pos {X : Type*} [PseudoMetricSpace X]
    [Fintype X] {q : ℝ} {c : X → ℝ} (hpos : 0 < Metric.negTypeFormSelf X q c) :
    ∃ p : X, 0 < c p * localPotential dist q c p :=
  exists_pos_mul_localPotential_of_negTypeForm_pos
    (by rwa [← Metric.negTypeFormSelf_eq_negTypeForm])

/-! ### Coefficient transport (`thm:transport`, `\eqref{eq:transport}`) -/

/-- Coefficient transport `T_p c` at basepoint `p` (`\eqref{eq:transport}`). -/
noncomputable def coeffTransport {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ)
    (p : X) (c : X → ℝ) (x : X) : ℝ := by
  classical exact if x = p then -localPotential d q c p else c x * d x p ^ q

/-- Definitional unfolding of `coeffTransport` with decidable equality. -/
theorem coeffTransport_def {X : Type*} [DecidableEq X] [Fintype X] (d : X → X → ℝ) (q : ℝ)
    (p : X) (c : X → ℝ) (x : X) :
    coeffTransport d q p c x = if x = p then -localPotential d q c p else c x * d x p ^ q := by
  by_cases hx : x = p <;> classical simp [coeffTransport, hx]

/-- Value of `coeffTransport` at the basepoint `p`. -/
@[simp, grind =]
theorem coeffTransport_self {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ)
    (p : X) (c : X → ℝ) : coeffTransport d q p c p = -localPotential d q c p := by
  classical simp [coeffTransport]

/-- Value of `coeffTransport` away from the basepoint `p`. -/
@[simp]
theorem coeffTransport_ne {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ)
    {p x : X} (hx : x ≠ p) (c : X → ℝ) : coeffTransport d q p c x = c x * d x p ^ q := by
  classical simp [coeffTransport, hx]

/-- Coefficient transport of zero weights is zero. -/
@[simp, grind =]
theorem coeffTransport_zero {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ) (p : X) :
    coeffTransport d q p 0 = 0 := by
  ext x; by_cases hx : x = p <;> simp [hx]

/-- Coefficient transport commutes with negation of weights. -/
@[simp, grind =]
theorem coeffTransport_neg {X : Type*} [Fintype X] (d : X → X → ℝ) (q : ℝ)
    (p : X) (c : X → ℝ) : coeffTransport d q p (-c) = -coeffTransport d q p c := by
  ext x; by_cases hx : x = p <;> simp [hx]

/-- Coefficient transport preserves the zero-sum property (`\eqref{eq:transport-zero}`). -/
theorem sum_coeffTransport_eq_zero {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {q : ℝ} (hq : q ≠ 0) (p : X) (c : X → ℝ) : ∑ x : X, coeffTransport dist q p c x = 0 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (coeffTransport dist q p c) (Finset.mem_univ p),
    coeffTransport_self]
  have hrest : ∑ x ∈ Finset.univ.erase p, coeffTransport dist q p c x =
      ∑ x ∈ Finset.univ.erase p, c x * dist x p ^ q :=
    Finset.sum_congr rfl fun x hx ↦ coeffTransport_ne dist q (Finset.ne_of_mem_erase hx) c
  have hpot : localPotential dist q c p = ∑ x ∈ Finset.univ.erase p, c x * dist x p ^ q := by
    rw [localPotential_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [dist_self, Real.zero_rpow hq, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [dist_comm p x]
  rw [hrest, hpot]; ring

/-- Zero-sum property of transported weights on `Metric.PtolemyInversion X p`. -/
theorem sum_ptolemyInversion_coeffTransport_eq_zero {X : Type*} [MetricSpace X]
    [Fintype X] {q : ℝ} (hq : q ≠ 0) (p : X) [Fintype (Metric.PtolemyInversion X p)]
    (c : X → ℝ) : ∑ u : Metric.PtolemyInversion X p, coeffTransport dist q p c u.val = 0 := by
  rw [Fintype.sum_equiv (Metric.ptolemyInversionEquiv X p)
    (fun u ↦ coeffTransport dist q p c u.val) (coeffTransport dist q p c)
    fun u ↦ by simp [Metric.ptolemyInversionEquiv_apply]]
  exact sum_coeffTransport_eq_zero hq p c

private lemma sum_split_base {X : Type*} [Fintype X] [DecidableEq X] (p : X) (F : X → X → ℝ) :
    ∑ x : X, ∑ y : X, F x y = F p p + (∑ y ∈ Finset.univ.erase p, F p y) +
      (∑ x ∈ Finset.univ.erase p, F x p) +
        ∑ x ∈ Finset.univ.erase p, ∑ y ∈ Finset.univ.erase p, F x y := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase Finset.univ (F p) (Finset.mem_univ p),
    Finset.sum_congr rfl (fun x _ ↦
      (Finset.add_sum_erase Finset.univ (F x) (Finset.mem_univ p)).symm),
    Finset.sum_add_distrib]; ring

/-- Quadratic-form covariance under metric inversion and coefficient transport
(`\eqref{eq:transport-invariance}`). -/
theorem negTypeForm_inversion_coeffTransport {X : Type*} [MetricSpace X] [Fintype X]
    {q : ℝ} (hq : q ≠ 0) (p : X) {c : X → ℝ} (hc : ∑ x : X, c x = 0) :
    Metric.negTypeForm (Metric.ptolemyInversionDist dist p) q id (coeffTransport dist q p c) =
      Metric.negTypeForm dist q id c := by
  classical
  let d' : X → X → ℝ := Metric.ptolemyInversionDist dist p
  let c' : X → ℝ := coeffTransport dist q p c
  have hsum_erase : ∑ x ∈ Finset.univ.erase p, c x = -c p := by
    have h := Finset.add_sum_erase Finset.univ c (Finset.mem_univ p); rw [hc] at h; linarith
  have hpot : localPotential dist q c p = ∑ y ∈ Finset.univ.erase p, c y * dist p y ^ q := by
    rw [localPotential_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    simp [Real.zero_rpow hq]
  have hrow_lhs : ∑ y ∈ Finset.univ.erase p, c' p * c' y * d' p y ^ q =
      c p * localPotential dist q c p := by
    have hterm : ∑ y ∈ Finset.univ.erase p, c' p * c' y * d' p y ^ q =
        ∑ y ∈ Finset.univ.erase p, (-localPotential dist q c p) * c y := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyp := Finset.ne_of_mem_erase hy
      have hdp := dist_pos.mpr hyp
      have hdp_pow : dist y p ^ q ≠ 0 := (Real.rpow_pos_of_pos hdp q).ne'
      simp only [c', d', coeffTransport_self, coeffTransport_ne dist q hyp c,
        Metric.ptolemyInversionDist_base_left dist hyp, dist_comm p y, one_div,
        Real.inv_rpow hdp.le]
      field_simp [hdp_pow]
    rw [hterm, ← Finset.mul_sum, hsum_erase]; ring
  have hcol_lhs : ∑ x ∈ Finset.univ.erase p, c' x * c' p * d' x p ^ q =
      c p * localPotential dist q c p := by
    rw [← hrow_lhs]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsym : d' x p = d' p x := Metric.ptolemyInversionDist_symm dist_comm p x p
    rw [hsym]; ring
  have hrow_rhs : ∑ y ∈ Finset.univ.erase p, c p * c y * dist p y ^ q =
      c p * localPotential dist q c p := by
    rw [hpot, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hcol_rhs : ∑ x ∈ Finset.univ.erase p, c x * c p * dist x p ^ q =
      c p * localPotential dist q c p := by
    rw [← hrow_rhs]; exact Finset.sum_congr rfl fun x _ ↦ by rw [dist_comm x p]; ring
  have hoff_eq : ∑ x ∈ Finset.univ.erase p, ∑ y ∈ Finset.univ.erase p, c' x * c' y * d' x y ^ q =
      ∑ x ∈ Finset.univ.erase p, ∑ y ∈ Finset.univ.erase p, c x * c y * dist x y ^ q := by
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hxp := Finset.ne_of_mem_erase hx; have hyp := Finset.ne_of_mem_erase hy
    by_cases hxy : x = y
    · subst hxy; simp [d', Metric.ptolemyInversionDist_self, Real.zero_rpow hq]
    · have hxp_pow : dist x p ^ q ≠ 0 := (Real.rpow_pos_of_pos (dist_pos.mpr hxp) q).ne'
      have hyp_pow : dist y p ^ q ≠ 0 := (Real.rpow_pos_of_pos (dist_pos.mpr hyp) q).ne'
      simp only [c', d', coeffTransport_ne dist q hxp c, coeffTransport_ne dist q hyp c,
        Metric.ptolemyInversionDist_of_ne dist hxy hxp hyp,
        Real.div_rpow dist_nonneg (mul_nonneg dist_nonneg dist_nonneg),
        Real.mul_rpow dist_nonneg dist_nonneg]
      field_simp [hxp_pow, hyp_pow]
  simp only [Metric.negTypeForm_def, id_eq]
  change ∑ x : X, ∑ y : X, c' x * c' y * d' x y ^ q = ∑ x : X, ∑ y : X, c x * c y * dist x y ^ q
  rw [sum_split_base p (fun x y ↦ c' x * c' y * d' x y ^ q),
    sum_split_base p (fun x y ↦ c x * c y * dist x y ^ q),
    show c' p * c' p * d' p p ^ q = 0 by
      simp [d', Metric.ptolemyInversionDist_self, Real.zero_rpow hq],
    show c p * c p * dist p p ^ q = 0 by simp [Real.zero_rpow hq],
    hrow_lhs, hcol_lhs, hrow_rhs, hcol_rhs, hoff_eq]

/-- Quadratic-form covariance on `Metric.PtolemyInversion X p`
(`\eqref{eq:transport-invariance}`). -/
theorem negTypeFormSelf_ptolemyInversion_coeffTransport {X : Type*} [MetricSpace X]
    [Metric.IsPtolemaic X] [Fintype X] {q : ℝ} (hq : q ≠ 0) (p : X)
    [Fintype (Metric.PtolemyInversion X p)] {c : X → ℝ} (hc : ∑ x : X, c x = 0) :
    Metric.negTypeFormSelf (Metric.PtolemyInversion X p) q
        (fun u ↦ coeffTransport dist q p c u.val) = Metric.negTypeFormSelf X q c := by
  let e : Metric.PtolemyInversion X p ≃ X := Metric.ptolemyInversionEquiv X p
  have hsum_eq : Metric.negTypeFormSelf (Metric.PtolemyInversion X p) q
        (fun u ↦ coeffTransport dist q p c u.val) =
      Metric.negTypeForm (Metric.ptolemyInversionDist dist p) q id
        (coeffTransport dist q p c) := by
    simp only [Metric.negTypeFormSelf_def, Metric.negTypeForm_def, id_eq]
    refine Fintype.sum_equiv e _ (fun x ↦ ∑ y : X, coeffTransport dist q p c x *
      coeffTransport dist q p c y * Metric.ptolemyInversionDist dist p x y ^ q) fun u ↦ ?_
    simp only [e, Metric.ptolemyInversionEquiv_apply]
    exact Fintype.sum_equiv e _ (fun y ↦ coeffTransport dist q p c u.val *
      coeffTransport dist q p c y * Metric.ptolemyInversionDist dist p u.val y ^ q)
      fun v ↦ by simp only [e, Metric.ptolemyInversionEquiv_apply, Metric.dist_ptolemyInversion]
  rw [hsum_eq, negTypeForm_inversion_coeffTransport hq p hc,
    ← Metric.negTypeFormSelf_eq_negTypeForm]

/-- Transfer of `negTypeForm_inversion_coeffTransport` to any `MetricSpace X` realizing
`Metric.ptolemyInversionDist`. -/
theorem negTypeFormSelf_of_dist_eq_ptolemyInversionDist {X : Type*} [Fintype X]
    (inst inst' : MetricSpace X) (p : X)
    (hdist : ∀ x y : X, @dist X inst'.toDist x y =
      Metric.ptolemyInversionDist (@dist X inst.toDist) p x y)
    {q : ℝ} (hq : q ≠ 0) {c : X → ℝ} (hc : ∑ x : X, c x = 0) :
    @Metric.negTypeFormSelf X inst'.toPseudoMetricSpace _ q
        (coeffTransport (@dist X inst.toDist) q p c) =
      @Metric.negTypeFormSelf X inst.toPseudoMetricSpace _ q c := by
  have hform : @Metric.negTypeFormSelf X inst'.toPseudoMetricSpace _ q
        (coeffTransport (@dist X inst.toDist) q p c) =
      Metric.negTypeForm (Metric.ptolemyInversionDist (@dist X inst.toDist) p) q id
        (coeffTransport (@dist X inst.toDist) q p c) := by
    simp only [Metric.negTypeFormSelf_def, Metric.negTypeForm_def, id_eq]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hdist x y]
  rw [hform]
  have hinv := @negTypeForm_inversion_coeffTransport X inst _ q hq p c hc
  rwa [← @Metric.negTypeFormSelf_eq_negTypeForm X inst.toPseudoMetricSpace _ q c] at hinv

/-- When `0 < c p * localPotential d q c p`, transport reverses the sign at `p`. -/
theorem coeffTransport_sign_reversed {X : Type*} [Fintype X] {d : X → X → ℝ} {q : ℝ}
    {p : X} {c : X → ℝ} (hp : 0 < c p * localPotential d q c p) :
    c p * coeffTransport d q p c p < 0 := by rw [coeffTransport_self]; linarith

/-- If `0 < c p * localPotential d q c p` and `0 < c p`, then `coeffTransport d q p c p < 0`. -/
theorem coeffTransport_neg_of_pos {X : Type*} [Fintype X] {d : X → X → ℝ} {q : ℝ}
    {p : X} {c : X → ℝ} (hp : 0 < c p * localPotential d q c p) (hc : 0 < c p) :
    coeffTransport d q p c p < 0 := by nlinarith [coeffTransport_sign_reversed hp]

/-- If `0 < c p * localPotential d q c p` and `c p < 0`, then `0 < coeffTransport d q p c p`. -/
theorem coeffTransport_pos_of_neg {X : Type*} [Fintype X] {d : X → X → ℝ} {q : ℝ}
    {p : X} {c : X → ℝ} (hp : 0 < c p * localPotential d q c p) (hc : c p < 0) :
    0 < coeffTransport d q p c p := by nlinarith [coeffTransport_sign_reversed hp]

/-- For `x ≠ p` in a metric space, `coeffTransport` preserves positivity (`thm:transport`). -/
theorem coeffTransport_pos_iff_of_ne {X : Type*} [MetricSpace X] [Fintype X] (q : ℝ)
    {p x : X} (hx : x ≠ p) (c : X → ℝ) : 0 < coeffTransport dist q p c x ↔ 0 < c x := by
  rw [coeffTransport_ne dist q hx c]
  exact mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos (dist_pos.mpr hx) q)

/-- For `x ≠ p` in a metric space, `coeffTransport` preserves negativity (`thm:transport`). -/
theorem coeffTransport_neg_iff_of_ne {X : Type*} [MetricSpace X] [Fintype X] (q : ℝ)
    {p x : X} (hx : x ≠ p) (c : X → ℝ) : coeffTransport dist q p c x < 0 ↔ c x < 0 := by
  rw [coeffTransport_ne dist q hx c]
  have hpos : 0 < dist x p ^ q := Real.rpow_pos_of_pos (dist_pos.mpr hx) q
  exact ⟨fun h ↦ neg_of_mul_neg_left h hpos.le, fun h ↦ mul_neg_of_neg_of_pos h hpos⟩

/-- For `x ≠ p` in a metric space, `coeffTransport` preserves zero entries. -/
theorem coeffTransport_eq_zero_iff_of_ne {X : Type*} [MetricSpace X] [Fintype X] (q : ℝ)
    {p x : X} (hx : x ≠ p) (c : X → ℝ) : coeffTransport dist q p c x = 0 ↔ c x = 0 := by
  rw [coeffTransport_ne dist q hx c, mul_eq_zero]
  exact or_iff_left (Real.rpow_pos_of_pos (dist_pos.mpr hx) q).ne'

/-- Number of strictly positive coordinates of `c : X → ℝ`. -/
noncomputable def posCount {X : Type*} [Fintype X] (c : X → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun x ↦ 0 < c x).card

/-- Definitional unfolding of `posCount`. -/
theorem posCount_def {X : Type*} [Fintype X] (c : X → ℝ) [DecidablePred (fun x : X ↦ 0 < c x)] :
    posCount c = (Finset.univ.filter fun x ↦ 0 < c x).card := by
  classical rw [posCount]; congr 1; ext x; simp

/-- Number of strictly negative coordinates of `c : X → ℝ`. -/
noncomputable def negCount {X : Type*} [Fintype X] (c : X → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun x ↦ c x < 0).card

/-- Definitional unfolding of `negCount`. -/
theorem negCount_def {X : Type*} [Fintype X] (c : X → ℝ) [DecidablePred (fun x : X ↦ c x < 0)] :
    negCount c = (Finset.univ.filter fun x ↦ c x < 0).card := by
  classical rw [negCount]; congr 1; ext x; simp

/-- Negating a weight vector swaps `posCount` and `negCount`. -/
@[simp, grind =]
theorem posCount_neg {X : Type*} [Fintype X] (c : X → ℝ) : posCount (-c) = negCount c := by
  classical simp [posCount, negCount]

/-- Negating a weight vector swaps `negCount` and `posCount`. -/
@[simp, grind =]
theorem negCount_neg {X : Type*} [Fintype X] (c : X → ℝ) : negCount (-c) = posCount c := by
  classical simp [posCount, negCount]

/-- A zero-sum vector with no positive entries is identically zero. -/
theorem eq_zero_of_posCount_eq_zero {X : Type*} [Fintype X] {c : X → ℝ}
    (hc : ∑ x : X, c x = 0) (h0 : posCount c = 0) : c = 0 := by
  classical
  have hle : ∀ x : X, c x ≤ 0 := fun x ↦ by
    by_contra hx; push Not at hx
    have hpos : 0 < posCount c := by rw [posCount_def]; exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩
    omega
  have hneg := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ neg_nonneg.mpr (hle x)).mp
    (by simp [Finset.sum_neg_distrib, hc] : ∑ x : X, (-c x) = 0)
  funext x; rw [Pi.zero_apply]; linarith [hneg x (Finset.mem_univ x)]

/-- A zero-sum vector with no negative entries is identically zero. -/
theorem eq_zero_of_negCount_eq_zero {X : Type*} [Fintype X] {c : X → ℝ}
    (hc : ∑ x : X, c x = 0) (h0 : negCount c = 0) : c = 0 := by
  have hneg : (-c) = 0 :=
    eq_zero_of_posCount_eq_zero (by simp [Finset.sum_neg_distrib, hc]) (by simpa using h0)
  funext x; simpa using congrFun hneg x

/-- Positive-support cardinality decreases by `1` under transport at a positive-weight `p`. -/
theorem posCount_coeffTransport_of_pos {X : Type*} [MetricSpace X] [Fintype X] (q : ℝ)
    {p : X} {c : X → ℝ} (hp : 0 < c p * localPotential dist q c p) (hc : 0 < c p) :
    posCount (coeffTransport dist q p c) = posCount c - 1 := by
  classical
  have hcp' := coeffTransport_neg_of_pos hp hc
  have heq : (Finset.univ.filter fun x ↦ 0 < coeffTransport dist q p c x) =
      (Finset.univ.filter fun x ↦ 0 < c x).erase p := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    by_cases hx : x = p
    · subst hx; exact ⟨fun h ↦ absurd h hcp'.not_gt, fun h ↦ absurd rfl h.1⟩
    · rw [coeffTransport_pos_iff_of_ne q hx c]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  rw [posCount_def, posCount_def, heq, Finset.card_erase_of_mem (by simp [hc])]

/-- Negative-support cardinality increases by `1` under transport at a positive-weight `p`. -/
theorem negCount_coeffTransport_of_pos {X : Type*} [MetricSpace X] [Fintype X] (q : ℝ)
    {p : X} {c : X → ℝ} (hp : 0 < c p * localPotential dist q c p) (hc : 0 < c p) :
    negCount (coeffTransport dist q p c) = negCount c + 1 := by
  classical
  have hcp' := coeffTransport_neg_of_pos hp hc
  have heq : (Finset.univ.filter fun x ↦ coeffTransport dist q p c x < 0) =
      insert p (Finset.univ.filter fun x ↦ c x < 0) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hx : x = p
    · subst hx; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hcp'⟩
    · rw [coeffTransport_neg_iff_of_ne q hx c]; exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hx⟩
  rw [negCount_def, negCount_def, heq, Finset.card_insert_of_notMem (by simp [hc.asymm])]

/-- Positive-support cardinality increases by `1` under transport at a negative-weight `p`. -/
theorem posCount_coeffTransport_of_neg {X : Type*} [MetricSpace X] [Fintype X] (q : ℝ)
    {p : X} {c : X → ℝ} (hp : 0 < c p * localPotential dist q c p) (hc : c p < 0) :
    posCount (coeffTransport dist q p c) = posCount c + 1 := by
  simpa using negCount_coeffTransport_of_pos q
    (by simpa using hp : 0 < (-c) p * localPotential dist q (-c) p) (by simpa using hc)

/-- Negative-support cardinality decreases by `1` under transport at a negative-weight `p`. -/
theorem negCount_coeffTransport_of_neg {X : Type*} [MetricSpace X] [Fintype X] (q : ℝ)
    {p : X} {c : X → ℝ} (hp : 0 < c p * localPotential dist q c p) (hc : c p < 0) :
    negCount (coeffTransport dist q p c) = negCount c - 1 := by
  simpa using posCount_coeffTransport_of_pos q
    (by simpa using hp : 0 < (-c) p * localPotential dist q (-c) p) (by simpa using hc)

/-- Transformed local potential at the inversion basepoint `p`
(`\eqref{eq:potential-transform-p}`). -/
theorem localPotential_coeffTransport_self {X : Type*} [MetricSpace X] [Fintype X]
    {q : ℝ} (hq : q ≠ 0) (p : X) {c : X → ℝ} (hc : ∑ x : X, c x = 0) :
    localPotential (Metric.ptolemyInversionDist dist p) q (coeffTransport dist q p c) p =
      -c p := by
  classical
  rw [localPotential_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  simp only [Metric.ptolemyInversionDist_self, Real.zero_rpow hq, mul_zero, zero_add]
  have hterms : ∑ y ∈ Finset.univ.erase p, coeffTransport dist q p c y *
      Metric.ptolemyInversionDist dist p p y ^ q = ∑ y ∈ Finset.univ.erase p, c y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyp := Finset.ne_of_mem_erase hy
    have hdp : 0 < dist y p := dist_pos.mpr hyp
    have hdp_pow : dist y p ^ q ≠ 0 := (Real.rpow_pos_of_pos hdp q).ne'
    simp only [coeffTransport_ne dist q hyp c, Metric.ptolemyInversionDist_base_left dist hyp,
      dist_comm p y, one_div, Real.inv_rpow hdp.le]
    field_simp [hdp_pow]
  have hsum := Finset.add_sum_erase Finset.univ c (Finset.mem_univ p)
  rw [hterms]; rw [hc] at hsum; linarith

/-- Transformed local potential away from the inversion basepoint `p`
(`\eqref{eq:potential-transform-x}`). -/
theorem localPotential_coeffTransport_ne {X : Type*} [MetricSpace X] [Fintype X]
    {q : ℝ} (hq : q ≠ 0) {p x : X} (hx : x ≠ p) (c : X → ℝ) :
    localPotential (Metric.ptolemyInversionDist dist p) q (coeffTransport dist q p c) x =
      (localPotential dist q c x - localPotential dist q c p - c p * dist x p ^ q) /
        dist x p ^ q := by
  classical
  have hdxp : 0 < dist x p := dist_pos.mpr hx
  have hxp_pow : dist x p ^ q ≠ 0 := (Real.rpow_pos_of_pos hdxp q).ne'
  have hxp_erase : x ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
  rw [localPotential_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase (Finset.univ.erase p) _ hxp_erase]
  simp only [coeffTransport_self, Metric.ptolemyInversionDist_base_right dist hx,
    Metric.ptolemyInversionDist_self, Real.zero_rpow hq, mul_zero, zero_add]
  have htail : ∑ y ∈ (Finset.univ.erase p).erase x, coeffTransport dist q p c y *
      Metric.ptolemyInversionDist dist p x y ^ q =
      (localPotential dist q c x - c p * dist x p ^ q) / dist x p ^ q := by
    rw [localPotential_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase (Finset.univ.erase p) _ hxp_erase]
    simp only [dist_self, Real.zero_rpow hq, mul_zero, zero_add, add_sub_cancel_left,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyx := (Finset.mem_erase.mp hy).1
    have hyp := Finset.ne_of_mem_erase (Finset.mem_erase.mp hy).2
    have hyp_pow : dist y p ^ q ≠ 0 := (Real.rpow_pos_of_pos (dist_pos.mpr hyp) q).ne'
    simp only [coeffTransport_ne dist q hyp c,
      Metric.ptolemyInversionDist_of_ne dist (Ne.symm hyx) hx hyp,
      Real.div_rpow dist_nonneg (mul_nonneg dist_nonneg dist_nonneg),
      Real.mul_rpow dist_nonneg dist_nonneg]
    field_simp [hxp_pow, hyp_pow]
  rw [htail, one_div, Real.inv_rpow hdxp.le]; field_simp [hxp_pow]; ring

/-- Coefficient transport under inversion is involutive (`\eqref{eq:transport-involution}`). -/
theorem coeffTransport_involutive {X : Type*} [MetricSpace X] [Fintype X]
    {q : ℝ} (hq : q ≠ 0) (p : X) {c : X → ℝ} (hc : ∑ x : X, c x = 0) :
    coeffTransport (Metric.ptolemyInversionDist dist p) q p (coeffTransport dist q p c) = c := by
  ext x; by_cases hx : x = p
  · subst hx; rw [coeffTransport_self, localPotential_coeffTransport_self hq x hc, neg_neg]
  · have hdxp : 0 < dist x p := dist_pos.mpr hx
    have hxp_pow : dist x p ^ q ≠ 0 := (Real.rpow_pos_of_pos hdxp q).ne'
    rw [coeffTransport_ne _ q hx, coeffTransport_ne _ q hx,
      Metric.ptolemyInversionDist_base_right dist hx, one_div, Real.inv_rpow hdxp.le]
    field_simp [hxp_pow]

/-! ### Support reduction (`thm:neighbor-reduction`--`cor:parity-support`) -/

/-- Sign-pattern `a + b` negative-type predicate on a class `C` of finite metric spaces. -/
def HasSignPatternNegType
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (q : ℝ) (a b : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [MetricSpace X], C X →
    ∀ c : X → ℝ, ∑ x : X, c x = 0 → posCount c = a → negCount c = b →
      Metric.negTypeFormSelf X q c ≤ 0

/-- Definitional unfolding of `HasSignPatternNegType`. -/
theorem hasSignPatternNegType_def
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (q : ℝ) (a b : ℕ) :
    HasSignPatternNegType C q a b = ∀ (X : Type) [Fintype X] [MetricSpace X], C X →
      ∀ c : X → ℝ, ∑ x : X, c x = 0 → posCount c = a → negCount c = b →
        Metric.negTypeFormSelf X q c ≤ 0 := by rfl

/-- Fixed-cardinality version of `HasSignPatternNegType` on `m`-point spaces in `C`. -/
def HasCardSignPatternNegType
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m : ℕ) (q : ℝ) (a b : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [MetricSpace X], Fintype.card X = m → C X →
    ∀ c : X → ℝ, ∑ x : X, c x = 0 → posCount c = a → negCount c = b →
      Metric.negTypeFormSelf X q c ≤ 0

/-- Definitional unfolding of `HasCardSignPatternNegType`. -/
theorem hasCardSignPatternNegType_def
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m : ℕ) (q : ℝ) (a b : ℕ) :
    HasCardSignPatternNegType C m q a b =
      ∀ (X : Type) [Fintype X] [MetricSpace X], Fintype.card X = m → C X →
        ∀ c : X → ℝ, ∑ x : X, c x = 0 → posCount c = a → negCount c = b →
          Metric.negTypeFormSelf X q c ≤ 0 := by rfl

/-- `HasSignPatternNegType` holds iff `HasCardSignPatternNegType` holds at all cardinalities. -/
theorem hasSignPatternNegType_iff_forall_card
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (q : ℝ) (a b : ℕ) :
    HasSignPatternNegType C q a b ↔ ∀ m : ℕ, HasCardSignPatternNegType C m q a b :=
  ⟨fun h _ X _ _ _ hC c hc ha hb ↦ h X hC c hc ha hb,
    fun h X _ _ hC c hc ha hb ↦ h (Fintype.card X) X rfl hC c hc ha hb⟩

/-- Closure of a finite metric-space class under metric inversion at any basepoint. -/
def IsInversionClosed (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) : Prop :=
  ∀ (X : Type) [Fintype X] (inst : MetricSpace X), @C X _ inst → ∀ p : X,
    ∃ inst' : MetricSpace X,
      (∀ x y : X, @dist X inst'.toDist x y =
        Metric.ptolemyInversionDist (@dist X inst.toDist) p x y) ∧ @C X _ inst'

/-- Definitional unfolding of `IsInversionClosed`. -/
theorem isInversionClosed_def (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) :
    IsInversionClosed C = ∀ (X : Type) [Fintype X] (inst : MetricSpace X), @C X _ inst → ∀ p : X,
      ∃ inst' : MetricSpace X, (∀ x y : X, @dist X inst'.toDist x y =
        Metric.ptolemyInversionDist (@dist X inst.toDist) p x y) ∧ @C X _ inst' := by rfl

/-- The class of finite Ptolemaic metric spaces is closed under metric inversion. -/
theorem isInversionClosed_isPtolemaic : IsInversionClosed (fun X _ _ ↦ Metric.IsPtolemaic X) := by
  intro X _ inst hptol p
  let instInv : MetricSpace (Metric.PtolemyInversion X p) :=
    @Metric.instMetricSpacePtolemyInversion X inst hptol p
  let inst' : MetricSpace X := @MetricSpace.induced X (Metric.PtolemyInversion X p)
    Metric.PtolemyInversion.of (fun _ _ h ↦ by cases h; rfl) instInv
  have hptol' : @Metric.IsPtolemaic X inst'.toPseudoMetricSpace :=
    @Metric.Isometry.isPtolemaic X (Metric.PtolemyInversion X p) inst'.toPseudoMetricSpace
      instInv.toPseudoMetricSpace Metric.PtolemyInversion.of (fun _ _ ↦ rfl)
      (@ptolemy_inversion_isPtolemaic X inst hptol p)
  exact ⟨inst', fun x y ↦ @Metric.dist_ptolemyInversion X inst hptol p ⟨x⟩ ⟨y⟩, hptol'⟩

/-- Closure of a finite metric-space class under snowflaking `d ↦ d ^ α` for `0 < α ≤ 1`. -/
def IsSnowflakeClosed (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) : Prop :=
  ∀ (X : Type) [Fintype X] (inst : MetricSpace X), @C X _ inst →
    ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      ∃ inst' : MetricSpace X,
        (∀ x y : X, @dist X inst'.toDist x y = (@dist X inst.toDist x y) ^ α) ∧ @C X _ inst'

/-- Definitional unfolding of `IsSnowflakeClosed`. -/
theorem isSnowflakeClosed_def (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) :
    IsSnowflakeClosed C = ∀ (X : Type) [Fintype X] (inst : MetricSpace X), @C X _ inst →
      ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∃ inst' : MetricSpace X,
        (∀ x y : X, @dist X inst'.toDist x y = (@dist X inst.toDist x y) ^ α) ∧
          @C X _ inst' := by rfl

/-- The class of finite Ptolemaic metric spaces is closed under snowflaking. -/
theorem isSnowflakeClosed_isPtolemaic : IsSnowflakeClosed (fun X _ _ ↦ Metric.IsPtolemaic X) := by
  intro X _ inst hptol α hα0 hα1
  have hnn : ∀ x y : X, 0 ≤ @dist X inst.toDist x y :=
    fun x y ↦ @dist_nonneg X inst.toPseudoMetricSpace x y
  let inst' : MetricSpace X :=
    { dist := fun x y ↦ (@dist X inst.toDist x y) ^ α
      dist_self := fun x ↦ by rw [@dist_self X inst.toPseudoMetricSpace, Real.zero_rpow hα0.ne']
      dist_comm := fun x y ↦ by rw [@dist_comm X inst.toPseudoMetricSpace]
      dist_triangle := fun x y z ↦ (Real.rpow_le_rpow (hnn x z)
        (@dist_triangle X inst.toPseudoMetricSpace x y z) hα0.le).trans
        (Real.rpow_add_le_add_rpow (hnn x y) (hnn y z) hα0.le hα1)
      eq_of_dist_eq_zero := fun {x y} h ↦ (@dist_eq_zero X inst).mp
        ((Real.rpow_eq_zero (hnn x y) hα0.ne').mp h) }
  refine ⟨inst', fun _ _ ↦ rfl, ⟨fun x y z w ↦ ?_⟩⟩
  change (@dist X inst.toDist x y) ^ α * (@dist X inst.toDist z w) ^ α ≤
    (@dist X inst.toDist x z) ^ α * (@dist X inst.toDist y w) ^ α +
      (@dist X inst.toDist x w) ^ α * (@dist X inst.toDist y z) ^ α
  rw [← Real.mul_rpow (hnn x y) (hnn z w), ← Real.mul_rpow (hnn x z) (hnn y w),
    ← Real.mul_rpow (hnn x w) (hnn y z)]
  exact (Real.rpow_le_rpow (mul_nonneg (hnn x y) (hnn z w))
    (@Metric.IsPtolemaic.ptolemy X inst.toPseudoMetricSpace hptol x y z w) hα0.le).trans
    (Real.rpow_add_le_add_rpow (mul_nonneg (hnn x z) (hnn y w))
      (mul_nonneg (hnn x w) (hnn y z)) hα0.le hα1)

/-- Sign pattern `0 + b` holds vacuously for every class, cardinality, and exponent. -/
theorem hasCardSignPatternNegType_zero_left
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m : ℕ) (q : ℝ) (b : ℕ) :
    HasCardSignPatternNegType C m q 0 b := fun _ _ _ _ _ c hc ha _ ↦ by
  rw [eq_zero_of_posCount_eq_zero hc ha, Metric.negTypeFormSelf_zero]

/-- Sign pattern `a + 0` holds vacuously for every class, cardinality, and exponent. -/
theorem hasCardSignPatternNegType_zero_right
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m : ℕ) (q : ℝ) (a : ℕ) :
    HasCardSignPatternNegType C m q a 0 := fun _ _ _ _ _ c hc _ hb ↦ by
  rw [eq_zero_of_negCount_eq_zero hc hb, Metric.negTypeFormSelf_zero]

/-- Sign pattern `0 + b` holds vacuously for every class and exponent. -/
theorem hasSignPatternNegType_zero_left
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (q : ℝ) (b : ℕ) :
    HasSignPatternNegType C q 0 b := (hasSignPatternNegType_iff_forall_card C q 0 b).mpr
  (fun m ↦ hasCardSignPatternNegType_zero_left C m q b)

/-- Sign pattern `a + 0` holds vacuously for every class and exponent. -/
theorem hasSignPatternNegType_zero_right
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (q : ℝ) (a : ℕ) :
    HasSignPatternNegType C q a 0 := (hasSignPatternNegType_iff_forall_card C q a 0).mpr
  (fun m ↦ hasCardSignPatternNegType_zero_right C m q a)

/-- Sign-pattern symmetry (`a + b` iff `b + a`) at fixed cardinality `m`. -/
theorem hasCardSignPatternNegType_symm
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m : ℕ) (q : ℝ) (a b : ℕ) :
    HasCardSignPatternNegType C m q a b ↔ HasCardSignPatternNegType C m q b a := by
  constructor <;> intro h X _ _ hm hC c hc ha hb
  · simpa [Metric.negTypeFormSelf_neg] using h X hm hC (-c)
      (by simp [Finset.sum_neg_distrib, hc]) (by simpa using hb) (by simpa using ha)
  · simpa [Metric.negTypeFormSelf_neg] using h X hm hC (-c)
      (by simp [Finset.sum_neg_distrib, hc]) (by simpa using hb) (by simpa using ha)

/-- Sign-pattern symmetry (`a + b` iff `b + a`). -/
theorem hasSignPatternNegType_symm
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (q : ℝ) (a b : ℕ) :
    HasSignPatternNegType C q a b ↔ HasSignPatternNegType C q b a := by
  simp only [hasSignPatternNegType_iff_forall_card]
  exact ⟨fun h m ↦ (hasCardSignPatternNegType_symm C m q a b).mp (h m),
    fun h m ↦ (hasCardSignPatternNegType_symm C m q a b).mpr (h m)⟩

/-- Fixed-cardinality reduction to adjacent support sizes (`thm:neighbor-reduction`). -/
theorem neighbor_reduction_card
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop}
    (hinv : IsInversionClosed C) {m : ℕ} {q : ℝ} (hq : 0 < q) {a b : ℕ}
    (hleft : HasCardSignPatternNegType C m q (a - 1) (b + 1))
    (hright : HasCardSignPatternNegType C m q (a + 1) (b - 1)) :
    HasCardSignPatternNegType C m q a b := by
  intro X _ inst hm hC c hc ha hb
  by_contra hgt; push Not at hgt
  obtain ⟨p, hp⟩ := exists_pos_mul_localPotential_of_negTypeFormSelf_pos hgt
  have hcp_ne : c p ≠ 0 := fun h0 ↦ by simp [h0] at hp
  obtain ⟨inst', hdist, hC'⟩ := hinv X inst hC p
  let c' : X → ℝ := coeffTransport (@dist X inst.toDist) q p c
  have hc'_sum : ∑ x : X, c' x = 0 :=
    @sum_coeffTransport_eq_zero X inst.toPseudoMetricSpace _ q hq.ne' p c
  have hform_eq : @Metric.negTypeFormSelf X inst'.toPseudoMetricSpace _ q c' =
      @Metric.negTypeFormSelf X inst.toPseudoMetricSpace _ q c :=
    negTypeFormSelf_of_dist_eq_ptolemyInversionDist inst inst' p hdist hq.ne' hc
  rcases lt_or_gt_of_ne hcp_ne with hneg | hpos
  · have hnonpos := @hright X _ inst' hm hC' c' hc'_sum
      (by rw [@posCount_coeffTransport_of_neg X inst _ q p c hp hneg, ha])
      (by rw [@negCount_coeffTransport_of_neg X inst _ q p c hp hneg, hb])
    linarith
  · have hnonpos := @hleft X _ inst' hm hC' c' hc'_sum
      (by rw [@posCount_coeffTransport_of_pos X inst _ q p c hp hpos, ha])
      (by rw [@negCount_coeffTransport_of_pos X inst _ q p c hp hpos, hb])
    linarith

/-- Reduction to adjacent support sizes (`thm:neighbor-reduction`). -/
theorem neighbor_reduction
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop}
    (hinv : IsInversionClosed C) {q : ℝ} (hq : 0 < q) {a b : ℕ}
    (hleft : HasSignPatternNegType C q (a - 1) (b + 1))
    (hright : HasSignPatternNegType C q (a + 1) (b - 1)) :
    HasSignPatternNegType C q a b := by
  rw [hasSignPatternNegType_iff_forall_card] at hleft hright ⊢
  exact fun m ↦ neighbor_reduction_card hinv hq (hleft m) (hright m)

/-- Fixed-cardinality balanced-support reduction (`thm:balanced-reduction`). -/
theorem balanced_reduction_card
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop}
    (hinv : IsInversionClosed C) {m : ℕ} {q : ℝ} (hq : 0 < q) {k : ℕ}
    (hadj : HasCardSignPatternNegType C m q (k - 1) (k + 1)) :
    HasCardSignPatternNegType C m q k k :=
  neighbor_reduction_card hinv hq hadj
    ((hasCardSignPatternNegType_symm C m q (k - 1) (k + 1)).mp hadj)

/-- Balanced-support reduction (`thm:balanced-reduction`). -/
theorem balanced_reduction
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop}
    (hinv : IsInversionClosed C) {q : ℝ} (hq : 0 < q) {k : ℕ}
    (hadj : HasSignPatternNegType C q (k - 1) (k + 1)) :
    HasSignPatternNegType C q k k :=
  neighbor_reduction hinv hq hadj ((hasSignPatternNegType_symm C q (k - 1) (k + 1)).mp hadj)

/-- Positive exponents `q > 0` for which pattern `a + (m - a)` holds on `m`-point spaces. -/
def supportExpSet
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m a : ℕ) : Set ℝ :=
  { q : ℝ | 0 < q ∧ HasCardSignPatternNegType C m q a (m - a) }

/-- Definitional unfolding of `supportExpSet`. -/
theorem supportExpSet_def
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m a : ℕ) :
    supportExpSet C m a = { q : ℝ | 0 < q ∧ HasCardSignPatternNegType C m q a (m - a) } := by rfl

/-- Membership characterization for `supportExpSet`. -/
@[simp, grind =]
theorem mem_supportExpSet_iff
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop} {m a : ℕ} {q : ℝ} :
    q ∈ supportExpSet C m a ↔ 0 < q ∧ HasCardSignPatternNegType C m q a (m - a) := by rfl

/-- Supremal exponent `τ_{m, a} ∈ [0, ∞]` for which pattern `a + (m - a)` holds on `C`. -/
noncomputable def supportExp
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m a : ℕ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' supportExpSet C m a)

/-- Definitional unfolding of `supportExp`. -/
theorem supportExp_def
    (C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop) (m a : ℕ) :
    supportExp C m a = sSup (ENNReal.ofReal '' supportExpSet C m a) := by rfl

/-- Snowflake closure makes fixed-pattern negative type downward closed in `q`. -/
theorem hasCardSignPatternNegType_mono_of_isSnowflakeClosed
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop}
    (hsnow : IsSnowflakeClosed C) {m a b : ℕ} {q q₀ : ℝ}
    (hq : 0 < q) (hq₀ : q ≤ q₀) (hvalid : HasCardSignPatternNegType C m q₀ a b) :
    HasCardSignPatternNegType C m q a b := by
  intro X _ inst hm hC c hc ha hb
  have hq₀_pos : 0 < q₀ := hq.trans_le hq₀
  obtain ⟨inst', hdist, hC'⟩ := hsnow X inst hC (div_pos hq hq₀_pos) ((div_le_one hq₀_pos).mpr hq₀)
  have hform : @Metric.negTypeFormSelf X inst.toPseudoMetricSpace _ q c =
      @Metric.negTypeFormSelf X inst'.toPseudoMetricSpace _ q₀ c := by
    simp only [Metric.negTypeFormSelf_def]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hdist x y, ← Real.rpow_mul (@dist_nonneg X inst.toPseudoMetricSpace x y),
      div_mul_cancel₀ q hq₀_pos.ne']
  rw [hform]; exact @hvalid X _ inst' hm hC' c hc ha hb

/-- Support-exponent minimum principle (`\eqref{eq:support-minimum-principle}`). -/
theorem support_minimum_principle
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop}
    (hinv : IsInversionClosed C) (hsnow : IsSnowflakeClosed C)
    {m a : ℕ} (ha : 1 < a) (ham : a + 1 < m) :
    min (supportExp C m (a - 1)) (supportExp C m (a + 1)) ≤ supportExp C m a := by
  refine le_of_forall_lt fun z hz ↦ ?_
  obtain ⟨_, ⟨q₁, hq₁, rfl⟩, hzq₁⟩ :=
    lt_sSup_iff.mp (lt_of_lt_of_le hz (min_le_left _ _))
  obtain ⟨_, ⟨q₂, hq₂, rfl⟩, hzq₂⟩ :=
    lt_sSup_iff.mp (lt_of_lt_of_le hz (min_le_right _ _))
  let q : ℝ := min q₁ q₂
  have hq_pos : 0 < q := lt_min hq₁.1 hq₂.1
  have hl : HasCardSignPatternNegType C m q (a - 1) ((m - a) + 1) := by
    simpa only [show m - (a - 1) = (m - a) + 1 by omega] using
      hasCardSignPatternNegType_mono_of_isSnowflakeClosed hsnow hq_pos (min_le_left _ _) hq₁.2
  have hr : HasCardSignPatternNegType C m q (a + 1) ((m - a) - 1) := by
    simpa only [show m - (a + 1) = (m - a) - 1 by omega] using
      hasCardSignPatternNegType_mono_of_isSnowflakeClosed hsnow hq_pos (min_le_right _ _) hq₂.2
  have hz_lt_q : z < ENNReal.ofReal q := by
    dsimp only [q]
    rcases le_total q₁ q₂ with h12 | h21 <;> [rwa [min_eq_left h12]; rwa [min_eq_right h21]]
  exact hz_lt_q.trans_le
    (le_sSup ⟨q, ⟨hq_pos, neighbor_reduction_card hinv hq_pos hl hr⟩, rfl⟩)

/-- Reduction of balanced sign patterns on `2 * k`-point Ptolemaic spaces
(`cor:balanced-redundant`). -/
theorem ptolemaic_balanced_redundant {k : ℕ} {q : ℝ} (hq : 0 < q)
    (hadj : HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) (2 * k) q
      (k - 1) (k + 1)) :
    HasCardSignPatternNegType (fun X _ _ ↦ Metric.IsPtolemaic X) (2 * k) q k k :=
  balanced_reduction_card isInversionClosed_isPtolemaic hq hadj

/-- Fixed-cardinality parity reduction (`cor:parity-support`). -/
theorem parity_support_reduction_card
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop}
    (hinv : IsInversionClosed C) {N : ℕ} {q : ℝ} (hq : 0 < q) (m : ℕ)
    (hodd : ∀ a' b' : ℕ, a' + b' = m → a' ≤ b' → Odd a' → HasCardSignPatternNegType C N q a' b')
    {a b : ℕ} (hab : a + b = m) (hle : a ≤ b) (hred : 2 ≤ b - a ∨ a = b) :
    HasCardSignPatternNegType C N q a b := by
  by_cases ha_odd : Odd a
  · exact hodd a b hab hle ha_odd
  · by_cases ha0 : a = 0
    · subst ha0; exact hasCardSignPatternNegType_zero_left C N q b
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ha_odd
      have hodd_sub : Odd (a - 1) := ⟨k - 1, by omega⟩
      have hodd_add : Odd (a + 1) := ⟨k, by omega⟩
      rcases hred with hgap | heq
      · exact neighbor_reduction_card hinv hq
          (hodd (a - 1) (b + 1) (by omega) (by omega) hodd_sub)
          (hodd (a + 1) (b - 1) (by omega) (by omega) hodd_add)
      · subst heq
        exact balanced_reduction_card hinv hq (hodd (a - 1) (a + 1) (by omega) (by omega) hodd_sub)

/-- Parity reduction at fixed total support `m` (`cor:parity-support`). -/
theorem parity_support_reduction
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop}
    (hinv : IsInversionClosed C) {q : ℝ} (hq : 0 < q) (m : ℕ)
    (hodd : ∀ a' b' : ℕ, a' + b' = m → a' ≤ b' → Odd a' → HasSignPatternNegType C q a' b')
    {a b : ℕ} (hab : a + b = m) (hle : a ≤ b) (hred : 2 ≤ b - a ∨ a = b) :
    HasSignPatternNegType C q a b := by
  simp only [hasSignPatternNegType_iff_forall_card] at hodd ⊢
  exact fun N ↦ parity_support_reduction_card hinv hq m (fun a' b' h1 h2 h3 ↦ hodd a' b' h1 h2 h3 N)
    hab hle hred

/-- All patterns of total support `m` except possibly `k + (k + 1)` with `k` even follow from odd
smaller-side patterns (`cor:parity-support`). -/
theorem parity_support_reduction_except_near_balanced
    {C : ∀ (X : Type) [Fintype X] [MetricSpace X], Prop}
    (hinv : IsInversionClosed C) {q : ℝ} (hq : 0 < q) (m : ℕ)
    (hodd : ∀ a' b' : ℕ, a' + b' = m → a' ≤ b' → Odd a' → HasSignPatternNegType C q a' b')
    {a b : ℕ} (hab : a + b = m) (hle : a ≤ b) (hne : ¬ (Even a ∧ b = a + 1)) :
    HasSignPatternNegType C q a b := by
  by_cases ha_odd : Odd a
  · exact hodd a b hab hle ha_odd
  · have hb_ne : b ≠ a + 1 := fun h ↦ hne ⟨Nat.not_odd_iff_even.mp ha_odd, h⟩
    exact parity_support_reduction hinv hq m hodd hab hle (by omega)

end Papers.arxiv_2608_20606
