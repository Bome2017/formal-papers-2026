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

public import Papers.arxiv_2601_04105.ConformableSemigroups
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Time Reparametrization, Generator Equality, and Mild Solutions of $C_0$-$\alpha$-Semigroups

Formalizes Sections 2.2, 4.4, and 5.2 of Khoulane, El Ghazouani, and El Omari (`arXiv:2601.04105`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 5.1 and 5.3
($\alpha$-hypercyclicity, $\alpha$-chaos, invariance of dynamical sets, and the
Desch–Schappacher–Webb criterion) live in `Papers.arxiv_2601_04105.ConformableChaos`.

## Main declarations

* `TimeReparametrization` (`ConformableC0Semigroup.restrictScalars`, `toClassicalSemigroup`,
  `ofClassicalSemigroup`, `toClassicalSemigroup_apply_clock`, `eq_toClassicalSemigroup_of_reparam`,
  `toClassicalSemigroup_restrictScalars_isComplexLinear`, `ofClassicalSemigroupComplex`,
  `toClassicalSemigroup_one`, `ofClassicalSemigroup_one`):
  bijective correspondence between conformable $C_0$-$\alpha$-semigroups and classical
  $C_0$-semigroups under $s = t^\alpha / \alpha$, uniqueness of the representation, and
  preservation of complex linearity.
* `GeneratorEquality` (`alphaGenerator_eq_classical_generator`,
  `alphaGenerator_eq_complexGenerator`, `ofClassicalSemigroupComplex_generator`,
  `alphaGenerator_tendsto_conformableDeriv`, `alphaGenerator_iff_tendsto_conformableDeriv`,
  `alphaGenerator_complex_tendsto_conformableDeriv`,
  `alphaGenerator_complex_iff_tendsto_conformableDeriv`):
  coincidence of the $\alpha$-generator and the classical generator under time reparametrization,
  and equivalence with the $\lim_{t \to 0^+} \mathcal{D}_t^\alpha(S(t)x)$ generator formula.
* `MildSolutions` (`IsConformableMildSolution`, `IsClassicalMildSolution`,
  `isConformableMildSolution_iff_isClassicalMildSolution`,
  `isClassicalMildSolution_iff_isConformableMildSolution`):
  mild solutions of conformable and classical Cauchy problems and their correspondence.

## Source correspondence

* `Confshyon.tex` (`arXiv:2601.04105`):
  * Section 2.2 (L367–378): `alphaGenerator_tendsto_conformableDeriv`,
    `alphaGenerator_iff_tendsto_conformableDeriv`,
    `alphaGenerator_complex_tendsto_conformableDeriv`,
    `alphaGenerator_complex_iff_tendsto_conformableDeriv`.
  * Section 4.4 (Lemma 1, Proposition 8, L705–834): `toClassicalSemigroup`, `ofClassicalSemigroup`,
    `IsConformableMildSolution`, `IsClassicalMildSolution`, `toClassicalSemigroup_apply_clock`,
    `eq_toClassicalSemigroup_of_reparam`, `isConformableMildSolution_iff_isClassicalMildSolution`,
    `isClassicalMildSolution_iff_isClassicalMildSolution`.
  * Section 5.2 (Lemma 3, L931–956): `alphaGenerator_eq_classical_generator`,
    `alphaGenerator_eq_complexGenerator`.
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2601_04105

/-! ### 1. Time-Reparametrized Classical $C_0$-Semigroup and Representation -/

section TimeReparametrization

/-- Restrict scalars of a conformable $C_0$-$\alpha$-semigroup along a normed algebra
extension. -/
def ConformableC0Semigroup.restrictScalars (𝕜' : Type*) {𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace 𝕜' X]
    [IsScalarTower 𝕜' 𝕜 X] (S : ConformableC0Semigroup 𝕜 α X) :
    ConformableC0Semigroup 𝕜' α X where
  toFun t := (S t).restrictScalars 𝕜'
  map_zero' := by ext x; exact S.toConformableSemigroup.map_zero_apply x
  map_conformable_add' r q := by
    ext x; exact S.toConformableSemigroup.map_conformable_add_apply r q x
  continuousAt_zero' := S.continuousAt_zero

/-- Pointwise action of `ConformableC0Semigroup.restrictScalars`. -/
@[simp, grind =]
theorem ConformableC0Semigroup.restrictScalars_apply (𝕜' : Type*) {𝕜 : Type*}
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace 𝕜' X]
    [IsScalarTower 𝕜' 𝕜 X] (S : ConformableC0Semigroup 𝕜 α X) (t : ℝ≥0) (x : X) :
    S.restrictScalars 𝕜' t x = S t x := by rfl

private lemma rpow_alpha_inv_alpha {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (x ^ α) ^ (1 / α) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hα.ne', Real.rpow_one]

private def clockNNReal {α : ℝ} (hα : 0 < α) (t : ℝ≥0) : ℝ≥0 :=
  ⟨conformableClock α (t : ℝ), conformableClock_nonneg hα t.2⟩

private def clockInvNNReal {α : ℝ} (hα : 0 < α) (s : ℝ≥0) : ℝ≥0 :=
  ⟨conformableClockInv α (s : ℝ), conformableClockInv_nonneg hα s.2⟩

private lemma clockInvNNReal_clockNNReal {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    clockInvNNReal hα (clockNNReal hα t) = t :=
  Subtype.ext (conformableClockInv_conformableClock hα t.2)

private lemma clockNNReal_clockInvNNReal {α : ℝ} (hα : 0 < α) (s : ℝ≥0) :
    clockNNReal hα (clockInvNNReal hα s) = s :=
  Subtype.ext (conformableClock_conformableClockInv hα s.2)

private lemma clockNNReal_zero {α : ℝ} (hα : 0 < α) : clockNNReal hα 0 = 0 :=
  Subtype.ext (conformableClock_zero hα)

private lemma clockInvNNReal_zero {α : ℝ} (hα : 0 < α) : clockInvNNReal hα 0 = 0 :=
  Subtype.ext (conformableClockInv_zero hα)

private lemma clockNNReal_pos_iff {α : ℝ} (hα : 0 < α) (t : ℝ≥0) :
    0 < clockNNReal hα t ↔ 0 < t :=
  ⟨fun h ↦ by
    by_contra ht; have ht0 : t = 0 := le_antisymm (not_lt.mp ht) t.2
    subst ht0; rw [clockNNReal_zero hα] at h; exact lt_irrefl 0 h,
   fun ht ↦ conformableClock_pos hα ht⟩

private lemma clockInvNNReal_pos_iff {α : ℝ} (hα : 0 < α) (s : ℝ≥0) :
    0 < clockInvNNReal hα s ↔ 0 < s :=
  ⟨fun h ↦ by
    by_contra hs; have hs0 : s = 0 := le_antisymm (not_lt.mp hs) s.2
    subst hs0; rw [clockInvNNReal_zero hα] at h; exact lt_irrefl 0 h,
   fun hs ↦ conformableClockInv_pos hα hs⟩

private lemma continuousAt_clockReal_zero {α : ℝ} (hα : 0 < α) :
    ContinuousAt (fun t : ℝ≥0 ↦ conformableClock α (t : ℝ)) 0 :=
  ((Real.continuousAt_rpow_const ((0 : ℝ≥0) : ℝ) α (Or.inr hα.le)).comp
    (NNReal.continuous_coe.continuousAt (x := (0 : ℝ≥0)))).div_const α

private lemma continuousAt_clockNNReal_zero {α : ℝ} (hα : 0 < α) :
    ContinuousAt (clockNNReal hα) 0 :=
  tendsto_subtype_rng.mpr (continuousAt_clockReal_zero hα).tendsto

private lemma continuousAt_clockInvNNReal_zero {α : ℝ} (hα : 0 < α) :
    ContinuousAt (clockInvNNReal hα) 0 := by
  have h1 : ContinuousAt (fun s : ℝ≥0 ↦ (α * (s : ℝ)) ^ (1 / α)) 0 :=
    ((Real.continuousAt_rpow_const (α * ((0 : ℝ≥0) : ℝ)) (1 / α)
      (Or.inr (one_div_pos.mpr hα).le)).comp
      (continuousAt_const.mul (continuousAt_id (x := ((0 : ℝ≥0) : ℝ))))).comp
      (NNReal.continuous_coe.continuousAt (x := (0 : ℝ≥0)))
  exact tendsto_subtype_rng.mpr h1.tendsto

/-- The classical $C_0$-semigroup $U(s) = S((\alpha s)^{1/\alpha})$ associated with a
conformable $C_0$-$\alpha$-semigroup $S$ for $\alpha > 0$. -/
def toClassicalSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) :
    TauCeti.Semigroups.StronglyContinuousSemigroup X where
  toFun s := S (clockInvNNReal hα s)
  map_zero' := by rw [clockInvNNReal_zero hα]; exact S.toConformableSemigroup.map_zero
  map_add' s q := by
    let r' : ℝ≥0 := ⟨α * (s : ℝ), mul_nonneg hα.le s.2⟩
    let q' : ℝ≥0 := ⟨α * (q : ℝ), mul_nonneg hα.le q.2⟩
    have hadd : clockInvNNReal hα (s + q) = conformableAdd α r' q' := by
      ext; rw [coe_conformableAdd]
      change conformableClockInv α ((s + q : ℝ≥0) : ℝ) = ((r' : ℝ) + (q' : ℝ)) ^ (1 / α)
      rw [conformableClockInv_apply, NNReal.coe_add, mul_add]; rfl
    rw [hadd, show clockInvNNReal hα s = conformablePow α r' from Subtype.ext rfl,
      show clockInvNNReal hα q = conformablePow α q' from Subtype.ext rfl]
    exact S.toConformableSemigroup.map_conformable_add r' q'
  continuousAt_zero' x :=
    (S.continuousAt_zero x).comp_of_eq (continuousAt_clockInvNNReal_zero hα)
      (clockInvNNReal_zero hα)

/-- Evaluation of `toClassicalSemigroup` at $s \in \mathbb{R}_{\ge 0}$. -/
@[simp, grind =]
theorem toClassicalSemigroup_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) (s : ℝ≥0) :
    toClassicalSemigroup hα S s =
      S ⟨conformableClockInv α (s : ℝ), conformableClockInv_nonneg hα s.2⟩ := by rfl

/-- Real-time evaluation of `toClassicalSemigroup` at $s \ge 0$. -/
theorem toClassicalSemigroup_realOperator_of_nonneg {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X)
    {s : ℝ} (hs : 0 ≤ s) :
    (toClassicalSemigroup hα S).realOperator s =
      S ⟨conformableClockInv α s, conformableClockInv_nonneg hα hs⟩ := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, toClassicalSemigroup_apply]
  congr 1; ext; simp [Real.coe_toNNReal s hs]

private lemma clockNNReal_conformableAdd {α : ℝ} (hα : 0 < α) (r q : ℝ≥0) :
    clockNNReal hα (conformableAdd α r q) =
      clockNNReal hα (conformablePow α r) + clockNNReal hα (conformablePow α q) := by
  ext
  change conformableClock α ((conformableAdd α r q : ℝ≥0) : ℝ) =
    conformableClock α ((conformablePow α r : ℝ≥0) : ℝ) +
      conformableClock α ((conformablePow α q : ℝ≥0) : ℝ)
  rw [conformableClock_apply, conformableClock_apply, conformableClock_apply,
    coe_conformableAdd, coe_conformablePow, coe_conformablePow,
    ← Real.rpow_mul (add_nonneg (NNReal.coe_nonneg r) (NNReal.coe_nonneg q)),
    ← Real.rpow_mul (NNReal.coe_nonneg r), ← Real.rpow_mul (NNReal.coe_nonneg q),
    one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one, add_div]

/-- Converse construction: the conformable $C_0$-$\alpha$-semigroup $S(t) = U(t^\alpha / \alpha)$
induced by a classical $C_0$-semigroup $U$ for $\alpha > 0$. -/
def ofClassicalSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    ConformableC0Semigroup ℝ α X where
  toFun t := U (clockNNReal hα t)
  map_zero' := by rw [clockNNReal_zero hα, U.map_zero]
  map_conformable_add' r q := by rw [clockNNReal_conformableAdd hα r q]; exact U.map_add _ _
  continuousAt_zero' x :=
    (U.continuousAt_zero x).comp_of_eq (continuousAt_clockNNReal_zero hα) (clockNNReal_zero hα)

/-- Evaluation of `ofClassicalSemigroup` at $t \in \mathbb{R}_{\ge 0}$. -/
@[simp, grind =]
theorem ofClassicalSemigroup_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (t : ℝ≥0) :
    ofClassicalSemigroup hα U t =
      U ⟨conformableClock α (t : ℝ), conformableClock_nonneg hα t.2⟩ := by rfl

/-- Left inverse property `toClassicalSemigroup hα (ofClassicalSemigroup hα U) = U`. -/
@[simp]
theorem toClassicalSemigroup_ofClassicalSemigroup {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {α : ℝ} (hα : 0 < α)
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    toClassicalSemigroup hα (ofClassicalSemigroup hα U) = U := by
  ext s x; rw [toClassicalSemigroup_apply]
  change (ofClassicalSemigroup hα U) (clockInvNNReal hα s) x = U s x
  rw [ofClassicalSemigroup_apply]; congr 2; exact clockNNReal_clockInvNNReal hα s

/-- Right inverse property `ofClassicalSemigroup hα (toClassicalSemigroup hα S) = S`. -/
@[simp]
theorem ofClassicalSemigroup_toClassicalSemigroup {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) :
    ofClassicalSemigroup hα (toClassicalSemigroup hα S) = S := by
  ext t x; rw [ofClassicalSemigroup_apply]
  change (toClassicalSemigroup hα S) (clockNNReal hα t) x = S t x
  rw [toClassicalSemigroup_apply]; congr 2; exact clockInvNNReal_clockNNReal hα t

/-- **Reparametrized representation (Proposition 8, L794–803)**:
$S(t) = U(t^\alpha / \alpha)$ for all $t \ge 0$, where $U = \mathrm{toClassicalSemigroup}(S)$. -/
theorem toClassicalSemigroup_apply_clock {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) {t : ℝ} (ht : 0 ≤ t) :
    S ⟨t, ht⟩ = (toClassicalSemigroup hα S).realOperator (conformableClock α t) := by
  rw [toClassicalSemigroup_realOperator_of_nonneg hα S (conformableClock_nonneg hα ht)]
  congr 1; ext; exact (conformableClockInv_conformableClock hα ht).symm

/-- Uniqueness of the reparametrized classical $C_0$-semigroup representing $S$ along
$\psi(t) = t^\alpha / \alpha$. -/
theorem eq_toClassicalSemigroup_of_reparam {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X)
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hU : ∀ t : ℝ≥0,
      S t = U ⟨conformableClock α (t : ℝ), conformableClock_nonneg hα t.2⟩) :
    U = toClassicalSemigroup hα S := by
  ext s x
  have h1 := hU (clockInvNNReal hα s)
  change S (clockInvNNReal hα s) = U (clockNNReal hα (clockInvNNReal hα s)) at h1
  rw [clockNNReal_clockInvNNReal hα s] at h1
  rw [← h1, toClassicalSemigroup_apply]; rfl

/-- If $S$ is a complex-linear $C_0$-$\alpha$-semigroup, then its associated real classical
$C_0$-semigroup is complex linear. -/
theorem toClassicalSemigroup_restrictScalars_isComplexLinear
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℂ α X) :
    (toClassicalSemigroup hα (S.restrictScalars ℝ)).IsComplexLinear :=
  (toClassicalSemigroup hα (S.restrictScalars ℝ)).isComplexLinear_iff.mpr fun s z x ↦
    (S (clockInvNNReal hα s)).map_smul z x

/-- Complex-linear converse construction: the complex-linear $C_0$-$\alpha$-semigroup
$S(t) = U(t^\alpha / \alpha)$ induced by a complex-linear classical $C_0$-semigroup $U$. -/
def ofClassicalSemigroupComplex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα : 0 < α) (U : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hU_C : U.IsComplexLinear) :
    ConformableC0Semigroup ℂ α X where
  toFun t :=
    U.complexLinearOperator hU_C ⟨conformableClock α (t : ℝ), conformableClock_nonneg hα t.2⟩
  map_zero' := by
    change U.complexLinearOperator hU_C (clockNNReal hα 0) = ContinuousLinearMap.id ℂ X
    rw [clockNNReal_zero hα, U.complexLinearOperator_zero hU_C]
  map_conformable_add' r q := by
    change U.complexLinearOperator hU_C (clockNNReal hα (conformableAdd α r q)) =
      (U.complexLinearOperator hU_C (clockNNReal hα (conformablePow α r))).comp
        (U.complexLinearOperator hU_C (clockNNReal hα (conformablePow α q)))
    rw [clockNNReal_conformableAdd hα r q, U.complexLinearOperator_add hU_C]
  continuousAt_zero' x := by
    have h := (U.continuousAt_zero x).comp_of_eq (continuousAt_clockNNReal_zero hα)
      (clockNNReal_zero hα)
    exact h.congr (Filter.Eventually.of_forall fun t ↦
      (U.complexLinearOperator_apply hU_C (clockNNReal hα t) x).symm)

/-- Evaluation of `ofClassicalSemigroupComplex` at $t \in \mathbb{R}_{\ge 0}$. -/
@[simp, grind =]
theorem ofClassicalSemigroupComplex_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα : 0 < α) (U : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hU_C : U.IsComplexLinear) (t : ℝ≥0) :
    ofClassicalSemigroupComplex hα U hU_C t =
      U.complexLinearOperator hU_C
        ⟨conformableClock α (t : ℝ), conformableClock_nonneg hα t.2⟩ := by rfl

/-- Real scalar restriction of `ofClassicalSemigroupComplex` recovers `ofClassicalSemigroup`. -/
@[simp]
theorem ofClassicalSemigroupComplex_restrictScalars
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα : 0 < α) (U : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hU_C : U.IsComplexLinear) :
    (ofClassicalSemigroupComplex hα U hU_C).restrictScalars ℝ =
      ofClassicalSemigroup hα U := by
  ext t x
  rw [ConformableC0Semigroup.restrictScalars_apply, ofClassicalSemigroupComplex_apply,
    ofClassicalSemigroup_apply]
  exact U.complexLinearOperator_apply hU_C _ x

/-- Limiting case $\alpha = 1$: `toClassicalSemigroup` recovers `toStronglyContinuousSemigroup`. -/
theorem toClassicalSemigroup_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ConformableC0Semigroup ℝ 1 X) :
    toClassicalSemigroup zero_lt_one S = S.toStronglyContinuousSemigroup := by
  ext s x
  rw [toClassicalSemigroup_apply, show (⟨conformableClockInv 1 (s : ℝ),
    conformableClockInv_nonneg zero_lt_one s.2⟩ : ℝ≥0) = s from
    Subtype.ext (conformableClockInv_one (s : ℝ))]
  rfl

/-- Limiting case $\alpha = 1$: `ofClassicalSemigroup` recovers `ofStronglyContinuousSemigroup`. -/
theorem ofClassicalSemigroup_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    ofClassicalSemigroup zero_lt_one U =
      ConformableC0Semigroup.ofStronglyContinuousSemigroup U := by
  ext t x
  rw [ofClassicalSemigroup_apply, show (⟨conformableClock 1 (t : ℝ),
    conformableClock_nonneg zero_lt_one t.2⟩ : ℝ≥0) = t from
    Subtype.ext (conformableClock_one (t : ℝ))]
  rfl

end TimeReparametrization

/-! ### 2. Equality of Generators under Time Reparametrization -/

section GeneratorEquality

private lemma tendsto_clockNNReal_nhdsWithin_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun t : ℝ≥0 ↦ conformableClock α (t : ℝ))
      (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ conformableClock_pos hα ht⟩
  have h0 : conformableClock α ((0 : ℝ≥0) : ℝ) = 0 := conformableClock_zero hα
  have hc := (continuousAt_clockReal_zero hα).tendsto
  rw [h0] at hc; exact tendsto_nhdsWithin_of_tendsto_nhds hc

private lemma tendsto_clockInvNNReal_nhdsWithin_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun s : ℝ ↦ clockInvNNReal hα s.toNNReal)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦
    (clockInvNNReal_pos_iff hα s.toNNReal).mpr (Real.toNNReal_pos.mpr hs)⟩
  have h0 : clockInvNNReal hα (0 : ℝ).toNNReal = 0 := by
    rw [Real.toNNReal_zero, clockInvNNReal_zero hα]
  have hc : ContinuousAt (fun s : ℝ ↦ clockInvNNReal hα s.toNNReal) 0 :=
    (continuousAt_clockInvNNReal_zero hα).comp_of_eq continuous_real_toNNReal.continuousAt
      Real.toNNReal_zero
  rw [← h0]; exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto

/-- **Equality of generators under time reparametrization (Lemma 1,
L750–761 & Lemma 3, L935–944)**: for $\alpha > 0$, the infinitesimal
$\alpha$-generator of a $C_0$-$\alpha$-semigroup $S$ coincides with the infinitesimal generator
of the time-reparametrized classical $C_0$-semigroup $U(s) = S((\alpha s)^{1/\alpha})$. -/
theorem alphaGenerator_eq_classical_generator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) :
    alphaGenerator S.toConformableSemigroup = (toClassicalSemigroup hα S).generator := by
  set U := toClassicalSemigroup hα S
  have hquot : ∀ x y : X,
      Filter.Tendsto (alphaGeneratorQuot S.toConformableSemigroup x)
        (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (nhds y) ↔
      Filter.Tendsto (fun s : ℝ ↦ (1 / s) • (U.realOperator s x - x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds y) := by
    intro x y
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · refine (h.comp (tendsto_clockInvNNReal_nhdsWithin_zero hα)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      dsimp only [Function.comp_apply]
      rw [alphaGeneratorQuot_def, Algebra.algebraMap_self, RingHom.id_apply, one_div]
      have harg : conformableClock α ((clockInvNNReal hα s.toNNReal : ℝ≥0) : ℝ) = s := by
        change conformableClock α (conformableClockInv α (s.toNNReal : ℝ)) = s
        rw [Real.coe_toNNReal s hs.le, conformableClock_conformableClockInv hα hs.le]
      have hop : S.toConformableSemigroup (clockInvNNReal hα s.toNNReal) = U.realOperator s := by
        rw [toClassicalSemigroup_realOperator_of_nonneg hα S hs.le,
          S.toConformableSemigroup_apply]
        congr 1; ext; change conformableClockInv α (s.toNNReal : ℝ) = conformableClockInv α s
        rw [Real.coe_toNNReal s hs.le]
      rw [harg, hop]
    · refine (h.comp (tendsto_clockNNReal_nhdsWithin_zero hα)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      dsimp only [Function.comp_apply]
      rw [alphaGeneratorQuot_def, Algebra.algebraMap_self, RingHom.id_apply, one_div,
        S.toConformableSemigroup_apply]
      have hop : U.realOperator (conformableClock α (t : ℝ)) = S t :=
        (toClassicalSemigroup_apply_clock hα S t.2).symm.trans
          (congrArg (fun u ↦ S u) (Subtype.ext rfl))
      rw [hop]
  have hdom : (alphaGenerator S.toConformableSemigroup).domain = U.generator.domain := by
    ext x
    rw [alphaGenerator_domain, mem_alphaGeneratorDomain_iff_tendsto, U.generator_domain,
      U.mem_domain_iff_tendsto]
    exact exists_congr (fun y ↦ hquot x y)
  refine LinearPMap.ext hdom fun x hx₁ _ ↦ ?_
  have ht₁ := (hquot x _).mp (alphaGenerator_tendsto S.toConformableSemigroup ⟨x, hx₁⟩)
  exact (U.generator_eq_of_tendsto (by rwa [← U.generator_domain]) ht₁).symm

private lemma linearPMap_apply_eq_of_eq {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A B : X →ₗ.[𝕜] X} (h : A = B) {x : X} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

private lemma complexGenerator_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {U V : TauCeti.Semigroups.StronglyContinuousSemigroup X} (h : U = V)
    (hU : U.IsComplexLinear) (hV : V.IsComplexLinear) :
    U.complexGenerator hU = V.complexGenerator hV := by
  subst h; rfl

private lemma alphaGenerator_restrictScalars_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (S : ConformableC0Semigroup ℂ α X) :
    (alphaGenerator S.toConformableSemigroup).restrictScalars ℝ =
      alphaGenerator (S.restrictScalars ℝ).toConformableSemigroup := by
  have hquot : ∀ x : X,
      alphaGeneratorQuot (S.restrictScalars ℝ).toConformableSemigroup x =
        alphaGeneratorQuot S.toConformableSemigroup x := fun x ↦ funext fun t ↦ by
    rw [alphaGeneratorQuot_def, alphaGeneratorQuot_def,
      S.toConformableSemigroup_apply, (S.restrictScalars ℝ).toConformableSemigroup_apply,
      ConformableC0Semigroup.restrictScalars_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← map_inv₀ (algebraMap ℝ ℂ), algebraMap_smul]
  have hdom : ((alphaGenerator S.toConformableSemigroup).restrictScalars ℝ).domain =
      (alphaGenerator (S.restrictScalars ℝ).toConformableSemigroup).domain := by
    ext x
    rw [LinearPMap.mem_restrictScalars_domain ℝ (alphaGenerator S.toConformableSemigroup),
      alphaGenerator_domain, mem_alphaGeneratorDomain_iff_tendsto, alphaGenerator_domain,
      mem_alphaGeneratorDomain_iff_tendsto, hquot x]
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  have hx₁' : x ∈ (alphaGenerator S.toConformableSemigroup).domain :=
    (LinearPMap.mem_restrictScalars_domain ℝ (alphaGenerator S.toConformableSemigroup)).mp hx₁
  rw [LinearPMap.restrictScalars_apply]
  have ht : Filter.Tendsto (alphaGeneratorQuot (S.restrictScalars ℝ).toConformableSemigroup x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (alphaGenerator S.toConformableSemigroup ⟨x, hx₁'⟩)) := by
    rw [hquot x]; exact alphaGenerator_tendsto S.toConformableSemigroup ⟨x, hx₁'⟩
  exact (alphaGenerator_eq_of_tendsto _ hx₂ ht).symm

private lemma alphaGenerator_restrictScalars_mem_and_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (S : ConformableC0Semigroup ℂ α X)
    {x : X} (hx : x ∈ (alphaGenerator S.toConformableSemigroup).domain) :
    ∃ hxR : x ∈ (alphaGenerator (S.restrictScalars ℝ).toConformableSemigroup).domain,
      alphaGenerator (S.restrictScalars ℝ).toConformableSemigroup ⟨x, hxR⟩ =
        alphaGenerator S.toConformableSemigroup ⟨x, hx⟩ := by
  have h := alphaGenerator_restrictScalars_eq S
  have hx' : x ∈ ((alphaGenerator S.toConformableSemigroup).restrictScalars ℝ).domain :=
    (LinearPMap.mem_restrictScalars_domain ℝ (alphaGenerator S.toConformableSemigroup)).mpr hx
  have hxR : x ∈ (alphaGenerator (S.restrictScalars ℝ).toConformableSemigroup).domain := by
    rwa [← h]
  refine ⟨hxR, (linearPMap_apply_eq_of_eq h hx' hxR).symm.trans ?_⟩
  exact LinearPMap.restrictScalars_apply ℝ (alphaGenerator S.toConformableSemigroup) ⟨x, hx'⟩

/-- Complex-linear version of `alphaGenerator_eq_classical_generator`: for a complex-linear
$C_0$-$\alpha$-semigroup $S$, its $\alpha$-generator equals the complex generator of
`toClassicalSemigroup hα (S.restrictScalars ℝ)`. -/
theorem alphaGenerator_eq_complexGenerator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℂ α X) :
    alphaGenerator S.toConformableSemigroup =
      (toClassicalSemigroup hα (S.restrictScalars ℝ)).complexGenerator
        (toClassicalSemigroup_restrictScalars_isComplexLinear hα S) := by
  let U := toClassicalSemigroup hα (S.restrictScalars ℝ)
  have hgen : U.generator = (alphaGenerator S.toConformableSemigroup).restrictScalars ℝ := by
    rw [alphaGenerator_restrictScalars_eq S]
    exact (alphaGenerator_eq_classical_generator hα (S.restrictScalars ℝ)).symm
  exact (U.complexGenerator_eq_of_generator_eq_restrictScalars
    (toClassicalSemigroup_restrictScalars_isComplexLinear hα S) hgen).symm

/-- Generator of `ofClassicalSemigroupComplex` coincides with `U.complexGenerator hU_C`. -/
theorem ofClassicalSemigroupComplex_generator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {α : ℝ} (hα : 0 < α) (U : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hU_C : U.IsComplexLinear) :
    alphaGenerator (ofClassicalSemigroupComplex hα U hU_C).toConformableSemigroup =
      U.complexGenerator hU_C := by
  have hUeq : toClassicalSemigroup hα
      ((ofClassicalSemigroupComplex hα U hU_C).restrictScalars ℝ) = U := by
    rw [ofClassicalSemigroupComplex_restrictScalars, toClassicalSemigroup_ofClassicalSemigroup]
  exact (alphaGenerator_eq_complexGenerator hα (ofClassicalSemigroupComplex hα U hU_C)).trans
    (complexGenerator_congr hUeq _ hU_C)

/-- **Forward conformable-derivative generator formula (`Confshyon.tex:367-378`)**: on a real
Banach space $X$, for every $x \in D(\mathcal{A})$, the orbit $t \mapsto S(t)x$ is conformably
differentiable at every $t > 0$ with $\mathcal{D}_t^\alpha(S(t)x) = S(t)(\mathcal{A} x)$, and
$\lim_{t \to 0^+} \mathcal{D}_t^\alpha(S(t)x) = \mathcal{A} x$. -/
theorem alphaGenerator_tendsto_conformableDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X)
    {x : X} (hx : x ∈ (alphaGenerator S.toConformableSemigroup).domain) :
    (∀ t : ℝ, ∀ ht : 0 < t,
      HasConformableDerivAt α (fun u : ℝ ↦ S u.toNNReal x)
        (S ⟨t, ht.le⟩ (alphaGenerator S.toConformableSemigroup ⟨x, hx⟩)) t) ∧
      Filter.Tendsto
        (fun t : ℝ ↦ conformableDeriv α (fun u : ℝ ↦ S u.toNNReal x) t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (alphaGenerator S.toConformableSemigroup ⟨x, hx⟩)) := by
  let U := toClassicalSemigroup hα S
  let y : X := alphaGenerator S.toConformableSemigroup ⟨x, hx⟩
  have hgen := alphaGenerator_eq_classical_generator hα S
  have hxU : x ∈ U.domain := by rw [← U.generator_domain, ← hgen]; exact hx
  have hUy : U.generator ⟨x, by rw [U.generator_domain]; exact hxU⟩ = y :=
    (linearPMap_apply_eq_of_eq hgen hx _).symm
  have hderiv : ∀ t : ℝ, ∀ ht : 0 < t,
      HasConformableDerivAt α (fun u : ℝ ↦ S u.toNNReal x) (S ⟨t, ht.le⟩ y) t := fun t ht ↦ by
    let s₀ : ℝ := conformableClock α t
    have hs₀ : 0 < s₀ := conformableClock_pos hα ht
    have hU_der : HasDerivWithinAt (fun r : ℝ ↦ U.realOperator r x) (U.realOperator s₀ y)
        (Set.Ici 0) s₀ := by
      have hd := U.realOperator_hasDerivWithinAt_Ici ⟨x, hxU⟩ hs₀.le
      rwa [U.realOperator_generator_map ⟨x, hxU⟩, hUy] at hd
    have hcomp := (hU_der.hasDerivAt (Ici_mem_nhds hs₀)).scomp t (hasDerivAt_conformableClock hα ht)
    have hev : (fun u : ℝ ↦ U.realOperator (conformableClock α u) x) =ᶠ[𝓝 t]
        fun u : ℝ ↦ S u.toNNReal x := by
      filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
      have hu_nn : (⟨u, hu.le⟩ : ℝ≥0) = u.toNNReal := Subtype.ext (Real.coe_toNNReal u hu.le).symm
      change U.realOperator (conformableClock α u) x = S u.toNNReal x
      rw [← toClassicalSemigroup_apply_clock hα S hu.le, hu_nn]
    have hf_der : HasDerivAt (fun u : ℝ ↦ S u.toNNReal x) (t ^ (α - 1) • S ⟨t, ht.le⟩ y) t := by
      simpa only [toClassicalSemigroup_apply_clock hα S ht.le, s₀] using
        hcomp.congr_of_eventuallyEq hev.symm
    have hcd := hf_der.hasConformableDerivAt α ht
    rwa [smul_smul, ← Real.rpow_add ht, sub_add_sub_cancel', sub_self, Real.rpow_zero,
      one_smul] at hcd
  refine ⟨hderiv, ?_⟩
  have hcont : Filter.Tendsto Real.toNNReal (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hc := (continuous_real_toNNReal.continuousAt (x := (0 : ℝ))).tendsto
    rw [Real.toNNReal_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have ht_nn : Filter.Tendsto (fun t : ℝ ↦ S t.toNNReal y)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds y) :=
    (S.continuousAt_zero_tendsto y).comp hcont
  refine ht_nn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [(hderiv t ht).conformableDeriv,
    show (⟨t, ht.le⟩ : ℝ≥0) = t.toNNReal from Subtype.ext (Real.coe_toNNReal t ht.le).symm]

/-- **Equivalence with the $\lim_{t \to 0^+} \mathcal{D}_t^\alpha(S(t)x)$ generator formula
(`Confshyon.tex:367-378`)**: on a real Banach space $X$, $x \in D(\mathcal{A})$ with
$\mathcal{A} x = y$ if and only if $t \mapsto S(t)x$ is conformably differentiable on $(0, \delta)$
for some $\delta > 0$ and $\lim_{t \to 0^+} \mathcal{D}_t^\alpha(S(t)x) = y$. -/
theorem alphaGenerator_iff_tendsto_conformableDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) (x y : X) :
    (∃ hx : x ∈ (alphaGenerator S.toConformableSemigroup).domain,
        alphaGenerator S.toConformableSemigroup ⟨x, hx⟩ = y) ↔
      (∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) δ,
          ConformableDifferentiableAt α (fun u : ℝ ↦ S u.toNNReal x) t) ∧
        Filter.Tendsto
          (fun t : ℝ ↦ conformableDeriv α (fun u : ℝ ↦ S u.toNNReal x) t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨1, zero_lt_one, fun t ht ↦
      ((alphaGenerator_tendsto_conformableDeriv hα S hx).1 t ht.1).conformableDifferentiableAt⟩,
      (alphaGenerator_tendsto_conformableDeriv hα S hx).2⟩
  · rintro ⟨⟨δ, hδ, hdiff⟩, htend⟩
    let U := toClassicalSemigroup hα S
    let f : ℝ → X := fun u ↦ S u.toNNReal x
    let δ' : ℝ := conformableClock α δ
    have hδ' : 0 < δ' := conformableClock_pos hα hδ
    have hclock_eq : ∀ {r : ℝ}, 0 < r → U.realOperator r x = f (conformableClockInv α r) := by
      intro r hr
      have hpos : 0 ≤ conformableClockInv α r := conformableClockInv_nonneg hα hr.le
      rw [toClassicalSemigroup_realOperator_of_nonneg hα S hr.le,
        show (⟨conformableClockInv α r, hpos⟩ : ℝ≥0) = (conformableClockInv α r).toNNReal from
          Subtype.ext (Real.coe_toNNReal _ hpos).symm]
    have hU_diff : ∀ s ∈ Set.Ioo (0 : ℝ) δ',
        DifferentiableAt ℝ (fun r : ℝ ↦ U.realOperator r x) s ∧
          deriv (fun r : ℝ ↦ U.realOperator r x) s =
            conformableDeriv α f (conformableClockInv α s) := by
      intro s ⟨hs0, hsδ'⟩
      let t := conformableClockInv α s
      have ht0 : 0 < t := conformableClockInv_pos hα hs0
      have htδ : t < δ := by
        by_contra hle; push Not at hle
        have hcle := (conformableClock_strictMonoOn hα).monotoneOn hδ.le ht0.le hle
        rw [conformableClock_conformableClockInv hα hs0.le] at hcle
        exact not_lt_of_ge hcle hsδ'
      have hev : (fun r : ℝ ↦ U.realOperator r x) =ᶠ[𝓝 s]
          fun r : ℝ ↦ f (conformableClockInv α r) := by
        filter_upwards [Ioi_mem_nhds hs0] with r hr; exact hclock_eq hr
      have hd1 : DifferentiableAt ℝ (fun r : ℝ ↦ f (conformableClockInv α r)) s := by
        have hd := (conformableDifferentiableAt_iff_differentiableAt_comp_clockInv hα ht0 f).mp
          (hdiff t ⟨ht0, htδ⟩)
        rwa [conformableClock_conformableClockInv hα hs0.le] at hd
      have hd_eq : deriv (fun r : ℝ ↦ f (conformableClockInv α r)) s = conformableDeriv α f t := by
        have hd := (conformableDeriv_eq_deriv_comp_clockInv hα ht0 f).symm
        rwa [conformableClock_conformableClockInv hα hs0.le] at hd
      exact ⟨hd1.congr_of_eventuallyEq hev, hev.deriv_eq.trans hd_eq⟩
    have hderiv_tendsto : Filter.Tendsto (fun s : ℝ ↦ deriv (fun r : ℝ ↦ U.realOperator r x) s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
      have hinv_tendsto : Filter.Tendsto (conformableClockInv α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ conformableClockInv_pos hα hs⟩
        have hc : ContinuousAt (conformableClockInv α) 0 :=
          (Real.continuousAt_rpow_const (α * 0) (1 / α)
            (Or.inr (one_div_pos.mpr hα).le)).comp
            (continuousAt_const.mul (continuousAt_id (x := (0 : ℝ))))
        have ht_hc := hc.tendsto; rw [conformableClockInv_zero hα] at ht_hc
        exact ht_hc.mono_left nhdsWithin_le_nhds
      refine (htend.comp hinv_tendsto).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hδ'] with s hs; exact (hU_diff s hs).2.symm
    have hquot_tendsto : Filter.Tendsto (fun s : ℝ ↦ (1 / s) • (U.realOperator s x - x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds y) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨η, hη, hη_spec⟩ :=
        (Metric.tendsto_nhdsWithin_nhds.mp hderiv_tendsto) (ε / 2) (half_pos hε)
      let η₀ : ℝ := min η δ'
      refine ⟨η₀, lt_min hη hδ', fun s (hs0 : 0 < s) hsd ↦ ?_⟩
      have hs_lt : s < η₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hs0] at hsd
      let g : ℝ → X := fun u ↦ U.realOperator u x - u • y
      have hbound_a : ∀ a ∈ Set.Ioo (0 : ℝ) s, ‖g s - g a‖ ≤ (ε / 2) * s := by
        intro a ⟨ha0, has⟩
        have hdiff_on : ∀ u ∈ Set.Ioo (a / 2) η₀, DifferentiableAt ℝ g u := fun u hu ↦
          ((hU_diff u ⟨(half_pos ha0).trans hu.1,
            hu.2.trans_le (min_le_right η δ')⟩).1).sub ((differentiableAt_id).smul_const y)
        have hnorm_on : ∀ u ∈ Set.Ioo (a / 2) η₀, ‖deriv g u‖ ≤ ε / 2 := fun u hu ↦ by
          have hu0 : 0 < u := (half_pos ha0).trans hu.1
          have hdu : HasDerivAt g (deriv (fun r : ℝ ↦ U.realOperator r x) u - (1 : ℝ) • y) u :=
            (hU_diff u ⟨hu0, hu.2.trans_le (min_le_right η δ')⟩).1.hasDerivAt.sub
              ((hasDerivAt_id u).smul_const y)
          rw [hdu.deriv, one_smul, ← dist_eq_norm]
          exact (hη_spec hu0 (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hu0]; exact hu.2.trans_le (min_le_left η δ'))).le
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_on hnorm_on
          (convex_Ioo _ _) ⟨half_lt_self ha0, has.trans hs_lt⟩ ⟨(half_lt_self ha0).trans has, hs_lt⟩
        have hdist_sa : ‖s - a‖ ≤ s := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr has.le)]; linarith
        exact hmvt.trans (mul_le_mul_of_nonneg_left hdist_sa (half_pos hε).le)
      have hg0 : Filter.Tendsto g (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
        have hU0 : Filter.Tendsto (fun a : ℝ ↦ U.realOperator a x)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
          have hc := ((U.continuous_realOperator_apply x).continuousAt (x := (0 : ℝ))).tendsto
          rw [U.realOperator_zero_apply] at hc; exact hc.mono_left nhdsWithin_le_nhds
        have hy0 : Filter.Tendsto (fun a : ℝ ↦ a • y)
            (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : X)) := by
          have hct : Filter.Tendsto (fun a : ℝ ↦ a • y) (nhds (0 : ℝ)) (nhds ((0 : ℝ) • y)) :=
            (continuous_id.smul continuous_const).continuousAt.tendsto
          rw [zero_smul] at hct
          exact hct.mono_left nhdsWithin_le_nhds
        simpa only [sub_zero] using hU0.sub hy0
      have hgs_bound : ‖g s - x‖ ≤ (ε / 2) * s :=
        le_of_tendsto (((continuous_const.sub continuous_id).norm.tendsto x).comp hg0)
          (by filter_upwards [Ioo_mem_nhdsGT hs0] with a ha; exact hbound_a a ha)
      have hdiff_eq : s • ((1 / s) • (U.realOperator s x - x) - y) = g s - x := by
        dsimp only [g]; rw [smul_sub, smul_smul, one_div, mul_inv_cancel₀ hs0.ne', one_smul]; abel
      have hnorm_eq : ‖(1 / s) • (U.realOperator s x - x) - y‖ = s⁻¹ * ‖g s - x‖ := by
        rw [← hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, inv_mul_cancel_left₀ hs0.ne']
      rw [dist_eq_norm, hnorm_eq]
      calc s⁻¹ * ‖g s - x‖ ≤ s⁻¹ * ((ε / 2) * s) :=
            mul_le_mul_of_nonneg_left hgs_bound (inv_nonneg.mpr hs0.le)
        _ = ε / 2 := by field_simp [hs0.ne']
        _ < ε := half_lt_self hε
    have hxU : x ∈ (alphaGenerator S.toConformableSemigroup).domain := by
      rw [alphaGenerator_eq_classical_generator hα S, U.generator_domain, U.mem_domain_iff_tendsto]
      exact ⟨y, hquot_tendsto⟩
    have hgen := alphaGenerator_eq_classical_generator hα S
    have hxU' : x ∈ U.generator.domain := by rwa [← hgen]
    exact ⟨hxU, (linearPMap_apply_eq_of_eq hgen hxU hxU').trans
      (U.generator_eq_of_tendsto (by rwa [← U.generator_domain]) hquot_tendsto)⟩

/-- **Forward conformable-derivative generator formula (`Confshyon.tex:367-378`)**: on a complex
Banach space $X$, for every $x \in D(\mathcal{A})$, the orbit $t \mapsto S(t)x$ is conformably
differentiable at every $t > 0$ with $\mathcal{D}_t^\alpha(S(t)x) = S(t)(\mathcal{A} x)$, and
$\lim_{t \to 0^+} \mathcal{D}_t^\alpha(S(t)x) = \mathcal{A} x$. -/
theorem alphaGenerator_complex_tendsto_conformableDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℂ α X)
    {x : X} (hx : x ∈ (alphaGenerator S.toConformableSemigroup).domain) :
    (∀ t : ℝ, ∀ ht : 0 < t,
      HasConformableDerivAt α (fun u : ℝ ↦ S u.toNNReal x)
        (S ⟨t, ht.le⟩ (alphaGenerator S.toConformableSemigroup ⟨x, hx⟩)) t) ∧
      Filter.Tendsto
        (fun t : ℝ ↦ conformableDeriv α (fun u : ℝ ↦ S u.toNNReal x) t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (alphaGenerator S.toConformableSemigroup ⟨x, hx⟩)) := by
  obtain ⟨hxR, hval⟩ := alphaGenerator_restrictScalars_mem_and_apply S hx
  have hres := alphaGenerator_tendsto_conformableDeriv hα (S.restrictScalars ℝ) hxR
  rwa [hval] at hres

/-- **Equivalence with the $\lim_{t \to 0^+} \mathcal{D}_t^\alpha(S(t)x)$ generator formula
(`Confshyon.tex:367-378`)**: on a complex Banach space $X$, $x \in D(\mathcal{A})$ with
$\mathcal{A} x = y$ if and only if $t \mapsto S(t)x$ is conformably differentiable on $(0, \delta)$
for some $\delta > 0$ and $\lim_{t \to 0^+} \mathcal{D}_t^\alpha(S(t)x) = y$. -/
theorem alphaGenerator_complex_iff_tendsto_conformableDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℂ α X) (x y : X) :
    (∃ hx : x ∈ (alphaGenerator S.toConformableSemigroup).domain,
        alphaGenerator S.toConformableSemigroup ⟨x, hx⟩ = y) ↔
      (∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) δ,
          ConformableDifferentiableAt α (fun u : ℝ ↦ S u.toNNReal x) t) ∧
        Filter.Tendsto
          (fun t : ℝ ↦ conformableDeriv α (fun u : ℝ ↦ S u.toNNReal x) t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
  refine Iff.trans ⟨fun ⟨hx, heq⟩ ↦ ?_, fun ⟨hxR, heq⟩ ↦ ?_⟩
    (alphaGenerator_iff_tendsto_conformableDeriv hα (S.restrictScalars ℝ) x y)
  · obtain ⟨hxR, hval⟩ := alphaGenerator_restrictScalars_mem_and_apply S hx
    exact ⟨hxR, hval.trans heq⟩
  · have hx : x ∈ (alphaGenerator S.toConformableSemigroup).domain :=
      (LinearPMap.mem_restrictScalars_domain ℝ (alphaGenerator S.toConformableSemigroup)).mp
        (by rwa [alphaGenerator_restrictScalars_eq S])
    obtain ⟨_, hval⟩ := alphaGenerator_restrictScalars_mem_and_apply S hx
    exact ⟨hx, hval.symm.trans heq⟩

end GeneratorEquality

/-! ### 3. Mild Solutions and Time-Change Correspondence -/

section MildSolutions

/-- A mapping $x : [0, \infty) \to X$ is a *mild solution* of the conformable Cauchy problem
$x^{(\alpha)}(t) = A x(t)$, $x(0) = x_0$, if $x(t) = S(t) x_0$ for all $t \ge 0$. -/
@[expose]
def IsConformableMildSolution {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : ConformableC0Semigroup 𝕜 α X) (x₀ : X) (x : ℝ → X) : Prop :=
  ∀ (t : ℝ) (ht : 0 ≤ t), x t = S ⟨t, ht⟩ x₀

theorem isConformableMildSolution_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : ConformableC0Semigroup 𝕜 α X) (x₀ : X) (x : ℝ → X) :
    IsConformableMildSolution S x₀ x = (∀ (t : ℝ) (ht : 0 ≤ t), x t = S ⟨t, ht⟩ x₀) := rfl

@[simp, grind =]
theorem isConformableMildSolution_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {α : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : ConformableC0Semigroup 𝕜 α X) (x₀ : X) (x : ℝ → X) :
    IsConformableMildSolution S x₀ x ↔ ∀ (t : ℝ) (ht : 0 ≤ t), x t = S ⟨t, ht⟩ x₀ := Iff.rfl

/-- A mapping $y : [0, \infty) \to X$ is a *mild solution* of the classical Cauchy problem
$y'(s) = B y(s)$, $y(0) = y_0$, if $y(s) = U(s) y_0$ for all $s \ge 0$. -/
@[expose]
def IsClassicalMildSolution {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (y₀ : X) (y : ℝ → X) : Prop :=
  ∀ s : ℝ, 0 ≤ s → y s = U.realOperator s y₀

theorem isClassicalMildSolution_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (y₀ : X) (y : ℝ → X) :
    IsClassicalMildSolution U y₀ y = (∀ s : ℝ, 0 ≤ s → y s = U.realOperator s y₀) := rfl

@[simp, grind =]
theorem isClassicalMildSolution_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : TauCeti.Semigroups.StronglyContinuousSemigroup X) (y₀ : X) (y : ℝ → X) :
    IsClassicalMildSolution U y₀ y ↔ ∀ s : ℝ, 0 ≤ s → y s = U.realOperator s y₀ := Iff.rfl

/-- **Correspondence of mild solutions (`Confshyon.tex`, Remark L818–833)**:
for $\alpha > 0$, $x$ is a conformable mild solution for $S$ with initial value $x_0$ iff
$y(s) = x((\alpha s)^{1/\alpha})$ is a classical mild solution for `toClassicalSemigroup hα S`
with initial value $x_0$. -/
theorem isConformableMildSolution_iff_isClassicalMildSolution
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) (x₀ : X) (x : ℝ → X) :
    IsConformableMildSolution S x₀ x ↔
      IsClassicalMildSolution (toClassicalSemigroup hα S) x₀
        (fun s : ℝ ↦ x (conformableClockInv α s)) := by
  refine ⟨fun hx s hs ↦ ?_, fun hy t ht ↦ ?_⟩
  · dsimp only
    rw [hx (conformableClockInv α s) (conformableClockInv_nonneg hα hs),
      toClassicalSemigroup_realOperator_of_nonneg hα S hs]
  · have h1 := hy (conformableClock α t) (conformableClock_nonneg hα ht)
    dsimp only at h1
    rwa [conformableClockInv_conformableClock hα ht,
      ← toClassicalSemigroup_apply_clock hα S ht] at h1

/-- Converse mild-solution correspondence: $y$ is a classical mild solution for
`toClassicalSemigroup hα S` with initial value $y_0$ iff $x(t) = y(t^\alpha / \alpha)$
is a conformable mild solution for $S$ with initial value $y_0$. -/
theorem isClassicalMildSolution_iff_isConformableMildSolution
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (hα : 0 < α) (S : ConformableC0Semigroup ℝ α X) (y₀ : X) (y : ℝ → X) :
    IsClassicalMildSolution (toClassicalSemigroup hα S) y₀ y ↔
      IsConformableMildSolution S y₀ (fun t : ℝ ↦ y (conformableClock α t)) := by
  refine ⟨fun hy t ht ↦ ?_, fun hx s hs ↦ ?_⟩
  · dsimp only
    rw [hy (conformableClock α t) (conformableClock_nonneg hα ht),
      ← toClassicalSemigroup_apply_clock hα S ht]
  · have h1 := hx (conformableClockInv α s) (conformableClockInv_nonneg hα hs)
    dsimp only at h1
    rwa [conformableClock_conformableClockInv hα hs,
      ← toClassicalSemigroup_realOperator_of_nonneg hα S hs] at h1

end MildSolutions

end Papers.arxiv_2601_04105
