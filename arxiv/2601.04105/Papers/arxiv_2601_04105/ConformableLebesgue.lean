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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Module

/-!
# Conformable Lebesgue Spaces and Time-Reparametrization Isometries

Formalizes Sections 3 and 4.3 of Khoulane, El Ghazouani, and El Omari (`arXiv:2601.04105`):
conformable Lebesgue spaces $L^{p,\alpha}(I) = L^p(I, t^{\alpha - 1}\,dt)$, $\sigma$-finiteness
of the weighted measure $d\mu_\alpha(t) = t^{\alpha - 1}\,dt$, completeness of $L^{p,\alpha}(I)$,
change of variables for conformable integration (`thm:int-timechange`), the isometric isomorphism
$U_p : L^{p,\alpha}(\mathbb{R}_+) \simeqₗᵢ[\mathbb{C}] L^p(0, \infty)$ (unitary for $p = 2$),
and the finite-interval counterpart on $(0, T)$ (`prop:isometry`).

## Main declarations

* `ConformableLp`, `conformableMeasure_one_of_subset_Ioi`, `conformableMeasure_one_Ioi`,
  `sigmaFinite_conformableMeasure`, `norm_rpow_conformableLp_eq_integral`,
  `norm_conformableLp_eq_integral`, `inner_conformableLp_two_eq_integral`,
  `conformableLp_completeSpace`:
  the conformable Lebesgue space $L^{p,\alpha}(I)$, classical $\alpha = 1$ reduction,
  $\sigma$-finiteness of `conformableMeasure`, explicit $L^{p,\alpha}$ norm and $L^{2,\alpha}$
  inner-product integral formulas, and Banach completeness.
* `conformableIntegral_eq_integral_clock`,
  `conformableIntervalIntegral_eq_intervalIntegral_clock`,
  `setIntegral_conformableMeasure_eq_conformableIntegral`,
  `setIntegral_conformableMeasure_eq_integral_clock`,
  `integrableOn_conformable_iff_integrableOn_clock`:
  change-of-variables and integrability equivalence for conformable integration
  (`thm:int-timechange`).
* `map_rpow_conformableMeasure_Ioi`, `map_rpow_inv_volume_Ioi`, `conformableLpIsometry`,
  `inner_conformableLpIsometry_two`, `conformableLpUnscaled`, `norm_conformableLpUnscaled`:
  pushforward measure identities under $x \mapsto x^\alpha$ and $\xi \mapsto \xi^{1/\alpha}$,
  the isometric isomorphism $U_p$ on $(0, \infty)$, unitarity of $U_2$, and the unscaled
  pullback on $(0, \infty)$.
* `conformableLpIntervalIsometry`, `conformableLpIntervalUnscaled`,
  `norm_conformableLpIntervalUnscaled`, `prop_isometry_unscaled_counterexample`:
  normalized finite-interval isometric isomorphism on $(0, T)$, scaling law for the unscaled
  pullback, and counterexample confirming the $\alpha^{-1/p}$ normalization (`prop:isometry`).

## Source correspondence

* `Confshyon.tex` (`arXiv:2601.04105`):
  * Section 3 (L408–437, L480–489): `ConformableLp`, `conformableMeasure_one_of_subset_Ioi`,
    `conformableMeasure_one_Ioi`, `sigmaFinite_conformableMeasure`,
    `norm_rpow_conformableLp_eq_integral`, `norm_conformableLp_eq_integral`,
    `conformableLp_completeSpace`.
  * Section 3 (Proposition 2, L442–469): `conformableLpUnscaled`,
    `norm_conformableLpUnscaled`, `conformableLpIntervalIsometry`,
    `conformableLpIntervalUnscaled`, `norm_conformableLpIntervalUnscaled`,
    `prop_isometry_unscaled_counterexample`.
  * Section 4.3 (Theorem 6, L619–638): `conformableIntegral_eq_integral_clock`,
    `conformableIntervalIntegral_eq_intervalIntegral_clock`,
    `setIntegral_conformableMeasure_eq_conformableIntegral`,
    `setIntegral_conformableMeasure_eq_integral_clock`,
    `integrableOn_conformable_iff_integrableOn_clock`.
  * Section 4.3 (L654–701): `map_rpow_conformableMeasure_Ioi`, `map_rpow_inv_volume_Ioi`,
    `conformableLpIsometry`, `inner_conformableLpIsometry_two`,
    `inner_conformableLp_two_eq_integral`.

## Formalization notes

* `Confshyon.tex:442-455` (Proposition 2): the unscaled pullback
  $(Uf)(s) = f(s^{1/\alpha})$ satisfies
  $\|Uf\|_{L^p(0, T^\alpha)} = \alpha^{1/p} \|f\|_{p,\alpha}$
  rather than $\|Uf\|_{L^p(0, T^\alpha)} = \|f\|_{p,\alpha}$ for $\alpha \in (0, 1)$, as noted in
  the paper's proof (L466–467) and realized explicitly by
  $(U_p f)(\xi) = \alpha^{-1/p} f(\xi^{1/\alpha})$ in Section 4.3 (L666). See
  `norm_conformableLpIntervalUnscaled` and `prop_isometry_unscaled_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2601_04105

/-! ### 1. Conformable Lebesgue Spaces, $\sigma$-Finiteness, and Completeness (Section 3) -/

section ConformableLpSpaces

/-- The conformable Lebesgue space $L^{p,\alpha}(I) = L^p(I, t^{\alpha - 1}\,dt)$. -/
abbrev ConformableLp (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞) (α : ℝ) (I : Set ℝ) :=
  MeasureTheory.Lp E p (conformableMeasure α I)

/-- For $\alpha = 1$ and $I \subseteq (0, \infty)$, the weighted conformable measure
$d\mu_1(t) = t^0\,dt$ reduces to Lebesgue measure restricted to $I$. -/
theorem conformableMeasure_one_of_subset_Ioi {I : Set ℝ} (hI : I ⊆ Set.Ioi (0 : ℝ)) :
    conformableMeasure 1 I = volume.restrict I := by
  rw [conformableMeasure_def]
  have hae_pos : ∀ᵐ ξ ∂(volume.restrict I), ξ ∈ Set.Ioi (0 : ℝ) :=
    ae_mono (Measure.restrict_mono hI le_rfl) (ae_restrict_mem measurableSet_Ioi)
  have hae : (fun ξ : ℝ ↦ ENNReal.ofReal (ξ ^ ((1 : ℝ) - 1))) =ᵐ[volume.restrict I] 1 := by
    filter_upwards [hae_pos] with ξ _
    simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, Pi.one_apply]
  rw [withDensity_congr_ae hae, withDensity_one]

/-- For $\alpha = 1$ on $(0, \infty)$, `conformableMeasure 1 (Set.Ioi 0)` reduces to
`volume.restrict (Set.Ioi 0)`. -/
@[simp]
theorem conformableMeasure_one_Ioi :
    conformableMeasure 1 (Set.Ioi (0 : ℝ)) = volume.restrict (Set.Ioi (0 : ℝ)) :=
  conformableMeasure_one_of_subset_Ioi Subset.rfl

/-- **Remark (Weighted formulation, `Confshyon.tex:430-437`)**: the weighted conformable measure
$d\mu_\alpha(t) = t^{\alpha - 1}\,dt$ on $I \subseteq \mathbb{R}$ is $\sigma$-finite. -/
instance sigmaFinite_conformableMeasure (α : ℝ) (I : Set ℝ) :
    SigmaFinite (conformableMeasure α I) := by
  rw [conformableMeasure_def]
  infer_instance

/-- Explicit integral formula for $\|f\|_{p,\alpha}^p$ (`Confshyon.tex:420-424`):
for $I \subseteq (0, \infty)$ measurable and $1 \le p < \infty$,
$$\|f\|_{p,\alpha}^p = \int_I |f(t)|^p\,t^{\alpha - 1}\,dt.$$ -/
theorem norm_rpow_conformableLp_eq_integral
    {I : Set ℝ} (hI_sub : I ⊆ Set.Ioi (0 : ℝ)) (hI_meas : MeasurableSet I)
    {α : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : ConformableLp ℂ p α I) :
    ‖f‖ ^ p.toReal = ∫ t in I, ‖f t‖ ^ p.toReal * t ^ (α - 1) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let fn : ℝ → ℂ := f
  have hfn_sm : StronglyMeasurable fn := Lp.stronglyMeasurable f
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable f),
    ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  change (∫⁻ t : ℝ, ‖fn t‖ₑ ^ p.toReal ∂conformableMeasure α I).toReal =
    ∫ t in I, ‖fn t‖ ^ p.toReal * t ^ (α - 1)
  rw [conformableMeasure_def]
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (α - 1))
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hg_meas : Measurable (fun t : ℝ ↦ ‖fn t‖ₑ ^ p.toReal) :=
    hfn_sm.eNorm.pow_const _
  rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict I) hw_meas hg_meas]
  let h : ℝ → ℝ := fun t ↦ ‖fn t‖ ^ p.toReal * t ^ (α - 1)
  have hh_meas : StronglyMeasurable h :=
    ((hfn_sm.norm.measurable.pow_const _).mul (measurable_id.pow_const _)).stronglyMeasurable
  have hh_nonneg : 0 ≤ᵐ[volume.restrict I] h := by
    filter_upwards [ae_restrict_mem hI_meas] with t ht
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (hI_sub ht).le _)
  rw [integral_eq_lintegral_of_nonneg_ae hh_nonneg hh_meas.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hI_meas] with t ht
  have ht_nn : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg (hI_sub ht).le _
  simp only [Pi.mul_apply, w, h, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
    ← ENNReal.ofReal_mul ht_nn, mul_comm]

/-- Explicit $L^{p,\alpha}(I)$ norm formula (`Confshyon.tex:420-424`):
$$\|f\|_{p,\alpha} = \left(\int_I |f(t)|^p\,t^{\alpha - 1}\,dt\right)^{1/p}.$$ -/
theorem norm_conformableLp_eq_integral
    {I : Set ℝ} (hI_sub : I ⊆ Set.Ioi (0 : ℝ)) (hI_meas : MeasurableSet I)
    {α : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : ConformableLp ℂ p α I) :
    ‖f‖ = (∫ t in I, ‖f t‖ ^ p.toReal * t ^ (α - 1)) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [← norm_rpow_conformableLp_eq_integral hI_sub hI_meas p hp f,
    ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Explicit weighted $L^{2,\alpha}(I)$ inner-product formula (`Confshyon.tex:700`):
$$\langle f_1, f_2 \rangle_{L^{2,\alpha}(I)}
= \int_I \langle f_1(t), f_2(t) \rangle_{\mathbb{C}}\,t^{\alpha - 1}\,dt.$$ -/
theorem inner_conformableLp_two_eq_integral
    {I : Set ℝ} (hI_sub : I ⊆ Set.Ioi (0 : ℝ)) (hI_meas : MeasurableSet I)
    {α : ℝ} (f₁ f₂ : ConformableLp ℂ 2 α I) :
    ⟪f₁, f₂⟫_ℂ = ∫ t in I, ⟪f₁ t, f₂ t⟫_ℂ * (t ^ (α - 1) : ℝ) := by
  let fn₁ : ℝ → ℂ := f₁
  let fn₂ : ℝ → ℂ := f₂
  rw [L2.inner_def]
  change ∫ t : ℝ, ⟪fn₁ t, fn₂ t⟫_ℂ ∂(conformableMeasure α I) =
    ∫ t in I, ⟪fn₁ t, fn₂ t⟫_ℂ * (t ^ (α - 1) : ℝ)
  rw [conformableMeasure_def]
  let w : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (t ^ (α - 1))
  have hw_meas : Measurable w := (measurable_id.pow_const _).real_toNNReal
  have hw_eq : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (α - 1))) = fun t ↦ (w t : ℝ≥0∞) := rfl
  rw [hw_eq, ← setIntegral_univ,
    setIntegral_withDensity_eq_setIntegral_smul hw_meas (fun t ↦ ⟪fn₁ t, fn₂ t⟫_ℂ)
      MeasurableSet.univ,
    setIntegral_univ]
  refine setIntegral_congr_fun hI_meas fun t ht ↦ ?_
  have ht_nn : 0 ≤ t ^ (α - 1) := Real.rpow_nonneg (hI_sub ht).le _
  rw [NNReal.smul_def, Real.coe_toNNReal _ ht_nn, Complex.real_smul, mul_comm]

/-- **Proposition (Banach property, `Confshyon.tex:480-489`)**: for every Banach space $E$,
$1 \le p \le \infty$, $\alpha \in \mathbb{R}$, and $I \subseteq \mathbb{R}$, $L^{p,\alpha}(I; E)$
is complete. -/
theorem conformableLp_completeSpace (E : Type*) [NormedAddCommGroup E] [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (I : Set ℝ) :
    CompleteSpace (ConformableLp E p α I) :=
  inferInstance

end ConformableLpSpaces

/-! ### 2. Change of Variables for Conformable Integration (`thm:int-timechange`, Section 4.3) -/

section ConformableIntegralChangeOfVariables

private lemma conformableClock_image_Ioo {α a x : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hax : a < x) :
    conformableClock α '' Set.Ioo a x =
      Set.Ioo (conformableClock α a) (conformableClock α x) := by
  ext u
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨τ, ⟨haτ, hτx⟩, rfl⟩
    have hτ0 : 0 ≤ τ := ha.trans haτ.le
    exact ⟨conformableClock_strictMonoOn hα ha hτ0 haτ,
      conformableClock_strictMonoOn hα hτ0 (ha.trans hax.le) hτx⟩
  · rintro ⟨hau, hux⟩
    have hu0 : 0 ≤ u := (conformableClock_nonneg hα ha).trans hau.le
    refine ⟨conformableClockInv α u, ⟨?_, ?_⟩, conformableClock_conformableClockInv hα hu0⟩
    · have hτ0 : 0 ≤ conformableClockInv α u := conformableClockInv_nonneg hα hu0
      rw [← (conformableClock_strictMonoOn hα).lt_iff_lt ha hτ0,
        conformableClock_conformableClockInv hα hu0]
      exact hau
    · have hτ0 : 0 ≤ conformableClockInv α u := conformableClockInv_nonneg hα hu0
      rw [← (conformableClock_strictMonoOn hα).lt_iff_lt hτ0 (ha.trans hax.le),
        conformableClock_conformableClockInv hα hu0]
      exact hux

/-- **Theorem (`thm:int-timechange`, `Confshyon.tex:619-638`)**: for $\alpha > 0$,
$0 \le a \le x$, and $f : \mathbb{R} \to E$,
$$\int_a^x f(\tau)\,\tau^{\alpha - 1}\,d\tau = \int_{\psi(a)}^{\psi(x)} f(\psi^{-1}(s))\,ds,$$
where $\psi(\tau) = \tau^\alpha / \alpha$ and $\psi^{-1}(s) = (\alpha s)^{1/\alpha}$. -/
theorem conformableIntegral_eq_integral_clock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a x : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hax : a ≤ x) (f : ℝ → E) :
    conformableIntegral α f a x =
      ∫ s in Set.Ioc (conformableClock α a) (conformableClock α x),
        f (conformableClockInv α s) := by
  rcases hax.eq_or_lt with rfl | hlt
  · simp [conformableIntegral_def]
  · rw [conformableIntegral_def, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← conformableClock_image_Ioo hα ha hlt]
    have hderiv : ∀ τ ∈ Set.Ioo a x,
        HasDerivWithinAt (conformableClock α) (τ ^ (α - 1)) (Set.Ioo a x) τ := fun τ hτ ↦
      (hasDerivAt_conformableClock hα (ha.trans_lt hτ.1)).hasDerivWithinAt
    have hinj : InjOn (conformableClock α) (Set.Ioo a x) :=
      (conformableClock_strictMonoOn hα).injOn.mono fun τ hτ ↦ ha.trans hτ.1.le
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hτ0 : 0 < τ := ha.trans_lt hτ.1
    rw [abs_of_pos (Real.rpow_pos_of_pos hτ0 _), conformableClockInv_conformableClock hα hτ0.le]

/-- Interval-integral form of `conformableIntegral_eq_integral_clock` (`thm:int-timechange`). -/
theorem conformableIntervalIntegral_eq_intervalIntegral_clock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a x : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hax : a ≤ x) (f : ℝ → E) :
    ∫ τ in a..x, τ ^ (α - 1) • f τ =
      ∫ s in (conformableClock α a)..(conformableClock α x), f (conformableClockInv α s) := by
  have hψax : conformableClock α a ≤ conformableClock α x :=
    (conformableClock_strictMonoOn hα).monotoneOn ha (ha.trans hax) hax
  rw [← conformableIntegral_eq_intervalIntegral α f hax,
    conformableIntegral_eq_integral_clock hα ha hax, intervalIntegral.integral_of_le hψax]

/-- Weighted-measure integral representation of `conformableIntegral` on $(a, x]$:
$$\int_{(a, x]} f(\tau)\,d\mu_\alpha(\tau) = \int_a^x f(\tau)\,\tau^{\alpha - 1}\,d\tau.$$ -/
theorem setIntegral_conformableMeasure_eq_conformableIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (f : ℝ → E) :
    ∫ τ in Set.Ioc a x, f τ ∂(conformableMeasure α (Set.Ioi 0)) =
      conformableIntegral α f a x := by
  rcases hax.eq_or_lt with rfl | _
  · simp [conformableIntegral_def]
  · rw [conformableIntegral_def, conformableMeasure_def]
    have hsub : Set.Ioo a x ⊆ Set.Ioi (0 : ℝ) := fun τ hτ ↦ ha.trans_lt hτ.1
    let w : ℝ → ℝ≥0 := fun ξ ↦ Real.toNNReal (ξ ^ (α - 1))
    have hw_meas : Measurable w := (measurable_id.pow_const _).real_toNNReal
    have hw_eq : (fun ξ : ℝ ↦ ENNReal.ofReal (ξ ^ (α - 1))) = fun ξ ↦ (w ξ : ℝ≥0∞) := rfl
    rw [hw_eq, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      setIntegral_withDensity_eq_setIntegral_smul hw_meas f measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hτ_nn : 0 ≤ τ ^ (α - 1) := Real.rpow_nonneg (ha.trans hτ.1.le) _
    rw [NNReal.smul_def, Real.coe_toNNReal _ hτ_nn]

/-- Weighted-measure integral form of `conformableIntegral_eq_integral_clock`:
$\int_{(a, x]} f(\tau)\,d\mu_\alpha(\tau) = \int_{\psi(a)}^{\psi(x)} f(\psi^{-1}(s))\,ds$. -/
theorem setIntegral_conformableMeasure_eq_integral_clock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a x : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hax : a ≤ x) (f : ℝ → E) :
    ∫ τ in Set.Ioc a x, f τ ∂(conformableMeasure α (Set.Ioi 0)) =
      ∫ s in Set.Ioc (conformableClock α a) (conformableClock α x),
        f (conformableClockInv α s) := by
  rw [setIntegral_conformableMeasure_eq_conformableIntegral α ha hax,
    conformableIntegral_eq_integral_clock hα ha hax]

/-- Integrability equivalence under the conformable clock change of variables
(`thm:int-timechange`, `Confshyon.tex:619-638`): for $\alpha > 0$ and $0 \le a \le x$,
$\tau \mapsto \tau^{\alpha - 1} f(\tau)$ is integrable on $(a, x]$ iff
$s \mapsto f(\psi^{-1}(s))$ is integrable on $(\psi(a), \psi(x)]$. -/
theorem integrableOn_conformable_iff_integrableOn_clock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a x : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hax : a ≤ x) (f : ℝ → E) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (α - 1) • f τ) (Set.Ioc a x) volume ↔
      IntegrableOn (fun s : ℝ ↦ f (conformableClockInv α s))
        (Set.Ioc (conformableClock α a) (conformableClock α x)) volume := by
  rcases hax.eq_or_lt with rfl | hlt
  · simp
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo, integrableOn_Ioc_iff_integrableOn_Ioo,
      ← conformableClock_image_Ioo hα ha hlt]
    have hderiv : ∀ τ ∈ Set.Ioo a x,
        HasDerivWithinAt (conformableClock α) (τ ^ (α - 1)) (Set.Ioo a x) τ := fun τ hτ ↦
      (hasDerivAt_conformableClock hα (ha.trans_lt hτ.1)).hasDerivWithinAt
    have hinj : InjOn (conformableClock α) (Set.Ioo a x) :=
      (conformableClock_strictMonoOn hα).injOn.mono fun τ hτ ↦ ha.trans hτ.1.le
    rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine integrableOn_congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo
    have hτ0 : 0 < τ := ha.trans_lt hτ.1
    rw [abs_of_pos (Real.rpow_pos_of_pos hτ0 _), conformableClockInv_conformableClock hα hτ0.le]

end ConformableIntegralChangeOfVariables

/-! ### 3. Measure Pushforwards and Isometric Isomorphism $U_p$ on $\mathbb{R}_+$ (Section 4.3) -/

section HalfLineIsometry

private lemma rpow_image_Ioi_inter {α : ℝ} (hα : 0 < α) (s : Set ℝ) :
    (fun x : ℝ ↦ x ^ α) '' (Set.Ioi (0 : ℝ) ∩ (fun x : ℝ ↦ x ^ α) ⁻¹' s) =
      Set.Ioi (0 : ℝ) ∩ s := by
  ext ξ
  simp only [mem_image, mem_inter_iff, mem_Ioi, mem_preimage]
  constructor
  · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact ⟨Real.rpow_pos_of_pos hx α, hxs⟩
  · rintro ⟨hξ, hξs⟩
    have hx_eq : (ξ ^ (1 / α)) ^ α = ξ := by
      rw [← Real.rpow_mul hξ.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    exact ⟨ξ ^ (1 / α), ⟨Real.rpow_pos_of_pos hξ _, by rwa [hx_eq]⟩, hx_eq⟩

private lemma rpow_image_Ioo_inter {T α : ℝ} (hT : 0 < T) (hα : 0 < α) (s : Set ℝ) :
    (fun x : ℝ ↦ x ^ α) '' (Set.Ioo (0 : ℝ) T ∩ (fun x : ℝ ↦ x ^ α) ⁻¹' s) =
      Set.Ioo (0 : ℝ) (T ^ α) ∩ s := by
  ext ξ
  simp only [mem_image, mem_inter_iff, mem_Ioo, mem_preimage]
  constructor
  · rintro ⟨x, ⟨⟨hx0, hxT⟩, hxs⟩, rfl⟩
    exact ⟨⟨Real.rpow_pos_of_pos hx0 α, Real.rpow_lt_rpow hx0.le hxT hα⟩, hxs⟩
  · rintro ⟨⟨hξ0, hξT⟩, hξs⟩
    have hx_eq : (ξ ^ (1 / α)) ^ α = ξ := by
      rw [← Real.rpow_mul hξ0.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    refine ⟨ξ ^ (1 / α), ⟨⟨Real.rpow_pos_of_pos hξ0 _, ?_⟩, ?_⟩, hx_eq⟩
    · have hT_eq : (T ^ α) ^ (1 / α) = T := by
        rw [← Real.rpow_mul hT.le, mul_one_div_cancel hα.ne', Real.rpow_one]
      rw [← hT_eq]
      exact Real.rpow_lt_rpow hξ0.le hξT (one_div_pos.mpr hα)
    · rwa [hx_eq]

private lemma pushforward_rpow_of_image_eq {α : ℝ} (hα : 0 < α) {I J : Set ℝ}
    (hI_sub : I ⊆ Set.Ioi (0 : ℝ)) (hI_meas : MeasurableSet I)
    (himg : ∀ s : Set ℝ,
      (fun x : ℝ ↦ x ^ α) '' (I ∩ (fun x : ℝ ↦ x ^ α) ⁻¹' s) = J ∩ s) :
    Measure.map (fun x : ℝ ↦ x ^ α) (conformableMeasure α I) =
      (ENNReal.ofReal α⁻¹) • volume.restrict J := by
  have hφm : Measurable (fun x : ℝ ↦ x ^ α) := measurable_id.pow_const α
  have hwdm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (α - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hφm hs, conformableMeasure_def, withDensity_apply _ (hφm hs),
    Measure.restrict_restrict (hφm hs), Set.inter_comm, smul_apply, smul_eq_mul,
    Measure.restrict_apply hs, Set.inter_comm]
  have hE : MeasurableSet (I ∩ (fun x : ℝ ↦ x ^ α) ⁻¹' s) := hI_meas.inter (hφm hs)
  have hderiv : ∀ x ∈ I ∩ (fun x : ℝ ↦ x ^ α) ⁻¹' s,
      HasDerivWithinAt (fun u : ℝ ↦ u ^ α) (α * x ^ (α - 1))
        (I ∩ (fun u : ℝ ↦ u ^ α) ⁻¹' s) x := fun x hx ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hI_sub hx.1).ne')).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u ^ α) (I ∩ (fun u : ℝ ↦ u ^ α) ⁻¹' s) := fun x hx y hy heq ↦ by
    have hx0 : 0 < x := hI_sub hx.1
    have hy0 : 0 < y := hI_sub hy.1
    have hx' := congrArg (fun u : ℝ ↦ u ^ (1 / α)) heq
    dsimp only at hx'
    rwa [← Real.rpow_mul hx0.le, ← Real.rpow_mul hy0.le, mul_one_div_cancel hα.ne',
      Real.rpow_one, Real.rpow_one] at hx'
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul hE hderiv hinj (fun _ ↦ (1 : ℝ≥0∞))
  rw [himg s, lintegral_one, Measure.restrict_apply_univ, Set.inter_comm] at hjac
  have hrhs : ∫⁻ x in I ∩ (fun u : ℝ ↦ u ^ α) ⁻¹' s,
      ENNReal.ofReal (|α * x ^ (α - 1)|) * 1 =
      ENNReal.ofReal α * ∫⁻ x in I ∩ (fun u : ℝ ↦ u ^ α) ⁻¹' s,
        ENNReal.ofReal (x ^ (α - 1)) := by
    rw [← lintegral_const_mul _ hwdm]
    refine setLIntegral_congr_fun hE fun x hx ↦ ?_
    have hx0 : 0 < x := hI_sub hx.1
    rw [mul_one, abs_of_pos (mul_pos hα (Real.rpow_pos_of_pos hx0 _)), ENNReal.ofReal_mul hα.le]
  rw [hrhs] at hjac
  rw [Set.inter_comm, hjac, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le),
    inv_mul_cancel₀ hα.ne', ENNReal.ofReal_one, one_mul]

private lemma ae_ofReal_smul_measure_iff {r : ℝ} (hr : 0 < r) {μ : Measure ℝ} {P : ℝ → Prop} :
    (∀ᵐ x ∂((ENNReal.ofReal r) • μ), P x) ↔ ∀ᵐ x ∂μ, P x := by
  have hc : (⟨r, hr.le⟩ : ℝ≥0) ≠ 0 := Subtype.ext_iff.not.mpr hr.ne'
  rw [ENNReal.ofReal_eq_coe_nnreal hr.le, ← ENNReal.smul_def]
  exact Measure.ae_smul_measure_iff hc

private lemma pushforward_rpow_inv_of_pushforward {α : ℝ} (hα : 0 < α) {I J : Set ℝ}
    (hI_sub : I ⊆ Set.Ioi (0 : ℝ)) (hI_meas : MeasurableSet I)
    (hmap : Measure.map (fun x : ℝ ↦ x ^ α) (conformableMeasure α I) =
      (ENNReal.ofReal α⁻¹) • volume.restrict J) :
    Measure.map (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict J) =
      (ENNReal.ofReal α) • conformableMeasure α I := by
  have hφm : Measurable (fun x : ℝ ↦ x ^ α) := measurable_id.pow_const α
  have hψm : Measurable (fun ξ : ℝ ↦ ξ ^ (1 / α)) := measurable_id.pow_const (1 / α)
  have hvol : Measure.map (fun x : ℝ ↦ x ^ α) ((ENNReal.ofReal α) • conformableMeasure α I) =
      volume.restrict J := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hφm hs, smul_apply, smul_eq_mul, ← Measure.map_apply hφm hs, hmap,
      smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hα.le,
      mul_inv_cancel₀ hα.ne', ENNReal.ofReal_one, one_mul]
  have hcomp_map : Measure.map (fun ξ : ℝ ↦ ξ ^ (1 / α))
      (Measure.map (fun x : ℝ ↦ x ^ α) ((ENNReal.ofReal α) • conformableMeasure α I)) =
      Measure.map ((fun ξ : ℝ ↦ ξ ^ (1 / α)) ∘ (fun x : ℝ ↦ x ^ α))
        ((ENNReal.ofReal α) • conformableMeasure α I) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hψm hs, Measure.map_apply hφm (hψm hs),
      Measure.map_apply (hψm.comp hφm) hs, Set.preimage_comp]
  rw [← hvol, hcomp_map]
  have hae : (fun ξ : ℝ ↦ ξ ^ (1 / α)) ∘ (fun x : ℝ ↦ x ^ α) =ᵐ[
      (ENNReal.ofReal α) • conformableMeasure α I] id := by
    refine (ae_ofReal_smul_measure_iff hα).mpr ?_
    rw [conformableMeasure_def]
    refine Measure.AbsolutelyContinuous.ae_eq (withDensity_absolutelyContinuous _ _) ?_
    filter_upwards [ae_restrict_mem hI_meas] with x hx
    have hx0 : 0 < x := hI_sub hx
    dsimp only [Function.comp_apply, id_eq]
    rw [← Real.rpow_mul hx0.le, mul_one_div_cancel hα.ne', Real.rpow_one]
  rw [Measure.map_congr hae, Measure.map_id]

/-- Pushforward of `conformableMeasure α (Set.Ioi 0)` under $x \mapsto x^\alpha$ for $\alpha > 0$:
$x^{\alpha - 1}\,dx = \alpha^{-1}\,d\xi$ on $(0, \infty)$ (`Confshyon.tex:676-677`). -/
theorem map_rpow_conformableMeasure_Ioi {α : ℝ} (hα : 0 < α) :
    Measure.map (fun x : ℝ ↦ x ^ α) (conformableMeasure α (Set.Ioi 0)) =
      (ENNReal.ofReal α⁻¹) • volume.restrict (Set.Ioi (0 : ℝ)) :=
  pushforward_rpow_of_image_eq hα Subset.rfl measurableSet_Ioi (rpow_image_Ioi_inter hα)

/-- Pushforward of Lebesgue measure on $(0, \infty)$ under $\xi \mapsto \xi^{1/\alpha}$ for
$\alpha > 0$: $d\xi = \alpha x^{\alpha - 1}\,dx$. -/
theorem map_rpow_inv_volume_Ioi {α : ℝ} (hα : 0 < α) :
    Measure.map (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict (Set.Ioi (0 : ℝ))) =
      (ENNReal.ofReal α) • conformableMeasure α (Set.Ioi 0) :=
  pushforward_rpow_inv_of_pushforward hα Subset.rfl measurableSet_Ioi
    (map_rpow_conformableMeasure_Ioi hα)

private def lpPullbackIsometry {α : ℝ} (hα : 0 < α) {I J : Set ℝ}
    (hI_sub : I ⊆ Set.Ioi (0 : ℝ)) (hI_meas : MeasurableSet I)
    (hJ_sub : J ⊆ Set.Ioi (0 : ℝ)) (hJ_meas : MeasurableSet J)
    (hmap_φ : Measure.map (fun x : ℝ ↦ x ^ α) (conformableMeasure α I) =
      (ENNReal.ofReal α⁻¹) • volume.restrict J)
    (hmap_ψ : Measure.map (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict J) =
      (ENNReal.ofReal α) • conformableMeasure α I)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ConformableLp ℂ p α I ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ p (volume.restrict J) := by
  set μ := conformableMeasure α I
  set ν := volume.restrict J
  have hφm : Measurable (fun x : ℝ ↦ x ^ α) := measurable_id.pow_const α
  have hψm : Measurable (fun ξ : ℝ ↦ ξ ^ (1 / α)) := measurable_id.pow_const (1 / α)
  have hf_φ : MeasurePreserving (fun x : ℝ ↦ x ^ α) μ ((ENNReal.ofReal α⁻¹) • ν) :=
    ⟨hφm, hmap_φ⟩
  have hf_ψ : MeasurePreserving (fun ξ : ℝ ↦ ξ ^ (1 / α)) ν ((ENNReal.ofReal α) • μ) :=
    ⟨hψm, hmap_ψ⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
  have hα_top : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hαinv_top : ENNReal.ofReal α⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hα_toReal : (ENNReal.ofReal α).toReal = α := ENNReal.toReal_ofReal hα.le
  let toFun : ConformableLp ℂ p α I →ₗ[ℂ] MeasureTheory.Lp ℂ p ν :=
    { toFun := fun f ↦ (α ^ (-(1 / p.toReal)) : ℝ) •
        Lp.compMeasurePreservingₗ ℂ (fun ξ : ℝ ↦ ξ ^ (1 / α)) hf_ψ
          (((Lp.memLp f).smul_measure hα_top).toLp f)
      map_add' := fun f g ↦ by
        rw [← smul_add, ← map_add]
        congr 2
        refine Lp.ext ?_
        have h1 := ((Lp.memLp (f + g)).smul_measure hα_top).coeFn_toLp
        have h2 := ((Lp.memLp f).smul_measure hα_top).coeFn_toLp
        have h3 := ((Lp.memLp g).smul_measure hα_top).coeFn_toLp
        have hadd : (↑(f + g) : ℝ → ℂ) =ᵐ[(ENNReal.ofReal α) • μ] (↑f : ℝ → ℂ) + ↑g :=
          (ae_ofReal_smul_measure_iff hα).mpr (Lp.coeFn_add f g)
        have hadd' := Lp.coeFn_add (((Lp.memLp f).smul_measure hα_top).toLp f)
          (((Lp.memLp g).smul_measure hα_top).toLp g)
        filter_upwards [h1, h2, h3, hadd, hadd'] with x hx1 hx2 hx3 hxadd hxadd'
        rw [hx1, hxadd, Pi.add_apply, hxadd', Pi.add_apply, hx2, hx3]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        have hsub : ((Lp.memLp (c • f)).smul_measure hα_top).toLp (c • f) =
            c • ((Lp.memLp f).smul_measure hα_top).toLp f := by
          refine Lp.ext ?_
          have h1 := ((Lp.memLp (c • f)).smul_measure hα_top).coeFn_toLp
          have h2 := ((Lp.memLp f).smul_measure hα_top).coeFn_toLp
          have hsm : (↑(c • f) : ℝ → ℂ) =ᵐ[(ENNReal.ofReal α) • μ] c • (↑f : ℝ → ℂ) :=
            (ae_ofReal_smul_measure_iff hα).mpr
              (Lp.coeFn_smul c f : (↑(c • f) : ℝ → ℂ) =ᵐ[μ] c • (↑f : ℝ → ℂ))
          have hsm' := Lp.coeFn_smul c (((Lp.memLp f).smul_measure hα_top).toLp f)
          filter_upwards [h1, h2, hsm, hsm'] with x hx1 hx2 hxsm hxsm'
          rw [hx1, hxsm, Pi.smul_apply, hxsm', Pi.smul_apply, hx2]
        rw [hsub, map_smul, smul_comm (α ^ (-(1 / p.toReal)) : ℝ) c] }
  let invFun : MeasureTheory.Lp ℂ p ν → ConformableLp ℂ p α I := fun g ↦
    (α ^ (1 / p.toReal) : ℝ) •
      Lp.compMeasurePreservingₗ ℂ (fun x : ℝ ↦ x ^ α) hf_φ
        (((Lp.memLp g).smul_measure hαinv_top).toLp g)
  have hto_ae : ∀ f : ConformableLp ℂ p α I,
      toFun f =ᵐ[ν] fun ξ ↦ (α ^ (-(1 / p.toReal)) : ℝ) • f (ξ ^ (1 / α)) := by
    intro f
    have h1 := Lp.coeFn_smul (α ^ (-(1 / p.toReal)) : ℝ)
      (Lp.compMeasurePreservingₗ ℂ (fun ξ : ℝ ↦ ξ ^ (1 / α)) hf_ψ
        (((Lp.memLp f).smul_measure hα_top).toLp f))
    have h2 := Lp.coeFn_compMeasurePreserving
      (((Lp.memLp f).smul_measure hα_top).toLp f) hf_ψ
    have h3 : (((Lp.memLp f).smul_measure hα_top).toLp f : ℝ → ℂ) =ᵐ[μ] f :=
      (ae_ofReal_smul_measure_iff hα).mp ((Lp.memLp f).smul_measure hα_top).coeFn_toLp
    have h4 := hf_ψ.quasiMeasurePreserving.ae_eq_comp
      ((ae_ofReal_smul_measure_iff hα).mpr h3)
    simp only [Lp.compMeasurePreservingₗ_apply, AddMonoidHom.toFun_eq_coe] at h1
    filter_upwards [h1, h2, h4] with ξ hx1 hx2 hx4
    dsimp only [toFun, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Lp.compMeasurePreservingₗ_apply, AddMonoidHom.toFun_eq_coe]
    dsimp only [Function.comp_apply] at hx2 hx4
    rw [hx1, Pi.smul_apply, hx2, hx4]
  have hinv_ae : ∀ g : MeasureTheory.Lp ℂ p ν,
      invFun g =ᵐ[μ] fun x ↦ (α ^ (1 / p.toReal) : ℝ) • g (x ^ α) := by
    intro g
    have h1 := Lp.coeFn_smul (α ^ (1 / p.toReal) : ℝ)
      (Lp.compMeasurePreservingₗ ℂ (fun x : ℝ ↦ x ^ α) hf_φ
        (((Lp.memLp g).smul_measure hαinv_top).toLp g))
    have h2 := Lp.coeFn_compMeasurePreserving
      (((Lp.memLp g).smul_measure hαinv_top).toLp g) hf_φ
    have h3 : (((Lp.memLp g).smul_measure hαinv_top).toLp g : ℝ → ℂ) =ᵐ[ν] g :=
      (ae_ofReal_smul_measure_iff hαinv).mp ((Lp.memLp g).smul_measure hαinv_top).coeFn_toLp
    have h4 := hf_φ.quasiMeasurePreserving.ae_eq_comp
      ((ae_ofReal_smul_measure_iff hαinv).mpr h3)
    simp only [Lp.compMeasurePreservingₗ_apply, AddMonoidHom.toFun_eq_coe] at h1
    filter_upwards [h1, h2, h4] with x hx1 hx2 hx4
    dsimp only [invFun]
    simp only [Lp.compMeasurePreservingₗ_apply, AddMonoidHom.toFun_eq_coe]
    dsimp only [Function.comp_apply] at hx2 hx4
    rw [hx1, Pi.smul_apply, hx2, hx4]
  exact
    { toFun := toFun
      map_add' := toFun.map_add'
      map_smul' := toFun.map_smul'
      invFun := invFun
      left_inv := fun f ↦ by
        refine Lp.ext ?_
        have hcomp := hf_φ.quasiMeasurePreserving.ae_eq_comp
          ((ae_ofReal_smul_measure_iff hαinv).mpr (hto_ae f))
        have hI : ∀ᵐ x ∂μ, x ∈ I := by
          dsimp only [μ]
          rw [conformableMeasure_def]
          exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem hI_meas)
        filter_upwards [hinv_ae (toFun f), hcomp, hI] with x hx1 hx2 hxI
        have hx0 : 0 < x := hI_sub hxI
        dsimp only [Function.comp_apply] at hx2
        rw [hx1, hx2, smul_smul, ← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero,
          one_smul, ← Real.rpow_mul hx0.le, mul_one_div_cancel hα.ne', Real.rpow_one]
      right_inv := fun g ↦ by
        refine Lp.ext ?_
        have hcomp := hf_ψ.quasiMeasurePreserving.ae_eq_comp
          ((ae_ofReal_smul_measure_iff hα).mpr (hinv_ae g))
        have hJ : ∀ᵐ ξ ∂ν, ξ ∈ J := ae_restrict_mem hJ_meas
        filter_upwards [hto_ae (invFun g), hcomp, hJ] with ξ hx1 hx2 hxJ
        have hξ0 : 0 < ξ := hJ_sub hxJ
        dsimp only [Function.comp_apply] at hx2
        rw [hx1, hx2, smul_smul, ← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero,
          one_smul, ← Real.rpow_mul hξ0.le, one_div_mul_cancel hα.ne', Real.rpow_one]
      norm_map' := fun f ↦ by
        change ‖(α ^ (-(1 / p.toReal)) : ℝ) •
          Lp.compMeasurePreservingₗ ℂ (fun ξ : ℝ ↦ ξ ^ (1 / α)) hf_ψ
            (((Lp.memLp f).smul_measure hα_top).toLp f)‖ = ‖f‖
        have h3 : (((Lp.memLp f).smul_measure hα_top).toLp f : ℝ → ℂ) =ᵐ[μ] f :=
          (ae_ofReal_smul_measure_iff hα).mp ((Lp.memLp f).smul_measure hα_top).coeFn_toLp
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hα _),
          Lp.compMeasurePreservingₗ_apply, AddMonoidHom.toFun_eq_coe,
          Lp.norm_compMeasurePreserving, Lp.norm_def,
          Lp.norm_def, eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hp, smul_eq_mul,
          eLpNorm_congr_ae h3, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hα_toReal, one_div,
          one_div, ENNReal.toReal_inv, ← mul_assoc, ← Real.rpow_add hα, neg_add_cancel,
          Real.rpow_zero, one_mul] }

private lemma lpPullbackIsometry_ae_eq {α : ℝ} (hα : 0 < α) {I J : Set ℝ}
    (hI_sub : I ⊆ Set.Ioi (0 : ℝ)) (hI_meas : MeasurableSet I)
    (hJ_sub : J ⊆ Set.Ioi (0 : ℝ)) (hJ_meas : MeasurableSet J)
    (hmap_φ : Measure.map (fun x : ℝ ↦ x ^ α) (conformableMeasure α I) =
      (ENNReal.ofReal α⁻¹) • volume.restrict J)
    (hmap_ψ : Measure.map (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict J) =
      (ENNReal.ofReal α) • conformableMeasure α I)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : ConformableLp ℂ p α I) :
    lpPullbackIsometry hα hI_sub hI_meas hJ_sub hJ_meas hmap_φ hmap_ψ p hp f =ᵐ[
      volume.restrict J]
      fun ξ ↦ (α ^ (-(1 / p.toReal)) : ℝ) • f (ξ ^ (1 / α)) := by
  have hα_top : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf_ψ : MeasurePreserving (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict J)
      ((ENNReal.ofReal α) • conformableMeasure α I) :=
    ⟨measurable_id.pow_const (1 / α), hmap_ψ⟩
  have h1 := Lp.coeFn_smul (α ^ (-(1 / p.toReal)) : ℝ)
    (Lp.compMeasurePreservingₗ ℂ (fun ξ : ℝ ↦ ξ ^ (1 / α)) hf_ψ
      (((Lp.memLp f).smul_measure hα_top).toLp f))
  have h2 := Lp.coeFn_compMeasurePreserving
    (((Lp.memLp f).smul_measure hα_top).toLp f) hf_ψ
  have h3 : (((Lp.memLp f).smul_measure hα_top).toLp f : ℝ → ℂ) =ᵐ[
      conformableMeasure α I] f :=
    (ae_ofReal_smul_measure_iff hα).mp ((Lp.memLp f).smul_measure hα_top).coeFn_toLp
  have h4 := hf_ψ.quasiMeasurePreserving.ae_eq_comp
    ((ae_ofReal_smul_measure_iff hα).mpr h3)
  simp only [Lp.compMeasurePreservingₗ_apply, AddMonoidHom.toFun_eq_coe] at h1
  filter_upwards [h1, h2, h4] with ξ hx1 hx2 hx4
  dsimp only [Function.comp_apply] at hx2 hx4
  exact hx1.trans (by rw [Pi.smul_apply, hx2, hx4])

private lemma lpPullbackIsometry_symm_ae_eq {α : ℝ} (hα : 0 < α) {I J : Set ℝ}
    (hI_sub : I ⊆ Set.Ioi (0 : ℝ)) (hI_meas : MeasurableSet I)
    (hJ_sub : J ⊆ Set.Ioi (0 : ℝ)) (hJ_meas : MeasurableSet J)
    (hmap_φ : Measure.map (fun x : ℝ ↦ x ^ α) (conformableMeasure α I) =
      (ENNReal.ofReal α⁻¹) • volume.restrict J)
    (hmap_ψ : Measure.map (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict J) =
      (ENNReal.ofReal α) • conformableMeasure α I)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (g : MeasureTheory.Lp ℂ p (volume.restrict J)) :
    (lpPullbackIsometry hα hI_sub hI_meas hJ_sub hJ_meas hmap_φ hmap_ψ p hp).symm g =ᵐ[
      conformableMeasure α I]
      fun x ↦ (α ^ (1 / p.toReal) : ℝ) • g (x ^ α) := by
  have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
  have hαinv_top : ENNReal.ofReal α⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf_φ : MeasurePreserving (fun x : ℝ ↦ x ^ α) (conformableMeasure α I)
      ((ENNReal.ofReal α⁻¹) • volume.restrict J) :=
    ⟨measurable_id.pow_const α, hmap_φ⟩
  have h1 := Lp.coeFn_smul (α ^ (1 / p.toReal) : ℝ)
    (Lp.compMeasurePreservingₗ ℂ (fun x : ℝ ↦ x ^ α) hf_φ
      (((Lp.memLp g).smul_measure hαinv_top).toLp g))
  have h2 := Lp.coeFn_compMeasurePreserving
    (((Lp.memLp g).smul_measure hαinv_top).toLp g) hf_φ
  have h3 : (((Lp.memLp g).smul_measure hαinv_top).toLp g : ℝ → ℂ) =ᵐ[volume.restrict J] g :=
    (ae_ofReal_smul_measure_iff hαinv).mp ((Lp.memLp g).smul_measure hαinv_top).coeFn_toLp
  have h4 := hf_φ.quasiMeasurePreserving.ae_eq_comp
    ((ae_ofReal_smul_measure_iff hαinv).mpr h3)
  simp only [Lp.compMeasurePreservingₗ_apply, AddMonoidHom.toFun_eq_coe] at h1
  filter_upwards [h1, h2, h4] with x hx1 hx2 hx4
  dsimp only [Function.comp_apply] at hx2 hx4
  exact hx1.trans (by rw [Pi.smul_apply, hx2, hx4])

/-- **Proposition (`Confshyon.tex:654-701`)**: for $\alpha > 0$ and $1 \le p < \infty$, the
normalized time-reparametrization operator
$$(U_p f)(\xi) = \alpha^{-1/p} f(\xi^{1/\alpha}),
\qquad (U_p^{-1} g)(x) = \alpha^{1/p} g(x^\alpha),$$
is a $\mathbb{C}$-linear isometric isomorphism
$U_p : L^{p,\alpha}(\mathbb{R}_+) \simeqₗᵢ[\mathbb{C}] L^p(0, \infty)$. -/
def conformableLpIsometry {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ConformableLp ℂ p α (Set.Ioi 0) ≃ₗᵢ[ℂ]
      MeasureTheory.Lp ℂ p (volume.restrict (Set.Ioi (0 : ℝ))) :=
  lpPullbackIsometry hα Subset.rfl measurableSet_Ioi Subset.rfl measurableSet_Ioi
    (map_rpow_conformableMeasure_Ioi hα) (map_rpow_inv_volume_Ioi hα) p hp

/-- Almost-everywhere formula $(U_p f)(\xi) = \alpha^{-1/p} f(\xi^{1/\alpha})$ on
$(0, \infty)$. -/
theorem conformableLpIsometry_ae_eq {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    conformableLpIsometry hα p hp f =ᵐ[volume.restrict (Set.Ioi 0)]
      fun ξ ↦ (α ^ (-(1 / p.toReal)) : ℝ) • f (ξ ^ (1 / α)) :=
  lpPullbackIsometry_ae_eq hα Subset.rfl measurableSet_Ioi Subset.rfl measurableSet_Ioi
    (map_rpow_conformableMeasure_Ioi hα) (map_rpow_inv_volume_Ioi hα) p hp f

/-- Almost-everywhere formula $(U_p^{-1} g)(x) = \alpha^{1/p} g(x^\alpha)$ with respect to
$d\mu_\alpha$ on $(0, \infty)$. -/
theorem conformableLpIsometry_symm_ae_eq {α : ℝ} (hα : 0 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (g : MeasureTheory.Lp ℂ p (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (conformableLpIsometry hα p hp).symm g =ᵐ[conformableMeasure α (Set.Ioi 0)]
      fun x ↦ (α ^ (1 / p.toReal) : ℝ) • g (x ^ α) :=
  lpPullbackIsometry_symm_ae_eq hα Subset.rfl measurableSet_Ioi Subset.rfl measurableSet_Ioi
    (map_rpow_conformableMeasure_Ioi hα) (map_rpow_inv_volume_Ioi hα) p hp g

/-- **Unitarity for $p = 2$ (`Confshyon.tex:672, 700`)**: for $\alpha > 0$,
$U_2 : L^{2,\alpha}(\mathbb{R}_+) \simeqₗᵢ[\mathbb{C}] L^2(0, \infty)$ preserves the complex
$L^2$-inner product. -/
theorem inner_conformableLpIsometry_two {α : ℝ} (hα : 0 < α)
    (f₁ f₂ : ConformableLp ℂ 2 α (Set.Ioi 0)) :
    ⟪conformableLpIsometry hα 2 (by norm_num) f₁,
      conformableLpIsometry hα 2 (by norm_num) f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ :=
  LinearIsometryEquiv.inner_map_map (conformableLpIsometry hα 2 (by norm_num)) f₁ f₂

/-- The unscaled pullback operator $(U f)(\xi) = f(\xi^{1/\alpha})$ from $L^{p,\alpha}(0, \infty)$
to $L^p(0, \infty)$ ($T = \infty$ case of `prop:isometry`, `Confshyon.tex:442-455`) as a
continuous $\mathbb{C}$-linear isomorphism. -/
@[expose] def conformableLpUnscaled {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ConformableLp ℂ p α (Set.Ioi 0) ≃L[ℂ]
      MeasureTheory.Lp ℂ p (volume.restrict (Set.Ioi (0 : ℝ))) :=
  let U₀ := (conformableLpIsometry hα p hp).toContinuousLinearEquiv
  let c : ℂ := algebraMap ℝ ℂ (α ^ (1 / p.toReal))
  let hc : c ≠ 0 := by
    simp only [c, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact (Real.rpow_pos_of_pos hα _).ne'
  { toLinearEquiv :=
      { toFun := fun f ↦ c • U₀ f
        map_add' := fun f g ↦ by rw [map_add, smul_add]
        map_smul' := fun r f ↦ by simp [smul_comm r c]
        invFun := fun g ↦ U₀.symm (c⁻¹ • g)
        left_inv := fun f ↦ by simp [inv_smul_smul₀ hc]
        right_inv := fun g ↦ by simp [smul_inv_smul₀ hc] }
    continuous_toFun := continuous_const_smul c |>.comp U₀.continuous
    continuous_invFun := U₀.symm.continuous.comp (continuous_const_smul c⁻¹) }

/-- Pointwise evaluation formula for `conformableLpUnscaled`. -/
@[simp]
theorem conformableLpUnscaled_apply {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    conformableLpUnscaled hα p hp f =
      (algebraMap ℝ ℂ (α ^ (1 / p.toReal))) • (conformableLpIsometry hα p hp f) :=
  rfl

/-- Almost-everywhere formula $(U f)(\xi) = f(\xi^{1/\alpha})$ for the unscaled pullback on
$(0, \infty)$. -/
theorem conformableLpUnscaled_ae_eq {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    conformableLpUnscaled hα p hp f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun ξ ↦ f (ξ ^ (1 / α)) := by
  rw [conformableLpUnscaled_apply]
  have h1 := Lp.coeFn_smul (algebraMap ℝ ℂ (α ^ (1 / p.toReal)))
    (conformableLpIsometry hα p hp f)
  have h2 := conformableLpIsometry_ae_eq hα p hp f
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  rw [hξ1, Pi.smul_apply, algebraMap_smul, hξ2, smul_smul, ← Real.rpow_add hα,
    add_neg_cancel, Real.rpow_zero, one_smul]

/-- Scaling identity for the unscaled pullback $(U f)(\xi) = f(\xi^{1/\alpha})$ on $(0, \infty)$:
$$\|U f\|_{L^p(0, \infty)} = \alpha^{1/p} \|f\|_{p,\alpha}.$$ -/
theorem norm_conformableLpUnscaled {α : ℝ} (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : ConformableLp ℂ p α (Set.Ioi 0)) :
    ‖conformableLpUnscaled hα p hp f‖ = α ^ (1 / p.toReal) * ‖f‖ := by
  rw [conformableLpUnscaled_apply, algebraMap_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hα _), LinearIsometryEquiv.norm_map]

end HalfLineIsometry

/-! ### 4. Finite-Interval Isometry and Erratum 1 Counterexample (`prop:isometry`, Section 3) -/

section FiniteIntervalIsometry

/-- Pushforward of `conformableMeasure α (Set.Ioo 0 T)` under $x \mapsto x^\alpha$ for
$0 < T$ and $0 < \alpha$. -/
theorem map_rpow_conformableMeasure_Ioo {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    Measure.map (fun x : ℝ ↦ x ^ α) (conformableMeasure α (Set.Ioo 0 T)) =
      (ENNReal.ofReal α⁻¹) • volume.restrict (Set.Ioo 0 (T ^ α)) :=
  pushforward_rpow_of_image_eq hα Set.Ioo_subset_Ioi_self measurableSet_Ioo
    (rpow_image_Ioo_inter hT hα)

/-- Pushforward of Lebesgue measure on $(0, T^\alpha)$ under $\xi \mapsto \xi^{1/\alpha}$ for
$0 < T$ and $0 < \alpha$. -/
theorem map_rpow_inv_volume_Ioo {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    Measure.map (fun ξ : ℝ ↦ ξ ^ (1 / α)) (volume.restrict (Set.Ioo 0 (T ^ α))) =
      (ENNReal.ofReal α) • conformableMeasure α (Set.Ioo 0 T) :=
  pushforward_rpow_inv_of_pushforward hα Set.Ioo_subset_Ioi_self measurableSet_Ioo
    (map_rpow_conformableMeasure_Ioo hT hα)

/-- Normalized finite-interval isometric isomorphism (`prop:isometry`, `Confshyon.tex:442-469`):
for $0 < T$, $0 < \alpha$, and $1 \le p < \infty$, the map
$(U_p f)(s) = \alpha^{-1/p} f(s^{1/\alpha})$ is a $\mathbb{C}$-linear isometric isomorphism
$L^{p,\alpha}(0, T) \simeqₗᵢ[\mathbb{C}] L^p(0, T^\alpha)$. -/
def conformableLpIntervalIsometry {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ConformableLp ℂ p α (Set.Ioo 0 T) ≃ₗᵢ[ℂ]
      MeasureTheory.Lp ℂ p (volume.restrict (Set.Ioo 0 (T ^ α))) :=
  lpPullbackIsometry hα Set.Ioo_subset_Ioi_self measurableSet_Ioo Set.Ioo_subset_Ioi_self
    measurableSet_Ioo (map_rpow_conformableMeasure_Ioo hT hα)
    (map_rpow_inv_volume_Ioo hT hα) p hp

/-- Almost-everywhere formula $(U_p f)(s) = \alpha^{-1/p} f(s^{1/\alpha})$ on $(0, T^\alpha)$. -/
theorem conformableLpIntervalIsometry_ae_eq {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : ConformableLp ℂ p α (Set.Ioo 0 T)) :
    conformableLpIntervalIsometry hT hα p hp f =ᵐ[volume.restrict (Set.Ioo 0 (T ^ α))]
      fun s ↦ (α ^ (-(1 / p.toReal)) : ℝ) • f (s ^ (1 / α)) :=
  lpPullbackIsometry_ae_eq hα Set.Ioo_subset_Ioi_self measurableSet_Ioo Set.Ioo_subset_Ioi_self
    measurableSet_Ioo (map_rpow_conformableMeasure_Ioo hT hα)
    (map_rpow_inv_volume_Ioo hT hα) p hp f

/-- Almost-everywhere formula $(U_p^{-1} g)(t) = \alpha^{1/p} g(t^\alpha)$ with respect to
$d\mu_\alpha$ on $(0, T)$. -/
theorem conformableLpIntervalIsometry_symm_ae_eq {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : MeasureTheory.Lp ℂ p (volume.restrict (Set.Ioo 0 (T ^ α)))) :
    (conformableLpIntervalIsometry hT hα p hp).symm g =ᵐ[conformableMeasure α (Set.Ioo 0 T)]
      fun t ↦ (α ^ (1 / p.toReal) : ℝ) • g (t ^ α) :=
  lpPullbackIsometry_symm_ae_eq hα Set.Ioo_subset_Ioi_self measurableSet_Ioo
    Set.Ioo_subset_Ioi_self measurableSet_Ioo (map_rpow_conformableMeasure_Ioo hT hα)
    (map_rpow_inv_volume_Ioo hT hα) p hp g

/-- The unscaled pullback operator $(U f)(s) = f(s^{1/\alpha})$ from $L^{p,\alpha}(0, T)$ to
$L^p(0, T^\alpha)$ (`Confshyon.tex:450-453`) as a continuous $\mathbb{C}$-linear isomorphism. -/
@[expose] def conformableLpIntervalUnscaled {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ConformableLp ℂ p α (Set.Ioo 0 T) ≃L[ℂ]
      MeasureTheory.Lp ℂ p (volume.restrict (Set.Ioo 0 (T ^ α))) :=
  let U₀ := (conformableLpIntervalIsometry hT hα p hp).toContinuousLinearEquiv
  let c : ℂ := algebraMap ℝ ℂ (α ^ (1 / p.toReal))
  let hc : c ≠ 0 := by
    simp only [c, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact (Real.rpow_pos_of_pos hα _).ne'
  { toLinearEquiv :=
      { toFun := fun f ↦ c • U₀ f
        map_add' := fun f g ↦ by rw [map_add, smul_add]
        map_smul' := fun r f ↦ by simp [smul_comm r c]
        invFun := fun g ↦ U₀.symm (c⁻¹ • g)
        left_inv := fun f ↦ by simp [inv_smul_smul₀ hc]
        right_inv := fun g ↦ by simp [smul_inv_smul₀ hc] }
    continuous_toFun := continuous_const_smul c |>.comp U₀.continuous
    continuous_invFun := U₀.symm.continuous.comp (continuous_const_smul c⁻¹) }

/-- Pointwise evaluation formula for `conformableLpIntervalUnscaled`. -/
@[simp]
theorem conformableLpIntervalUnscaled_apply {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : ConformableLp ℂ p α (Set.Ioo 0 T)) :
    conformableLpIntervalUnscaled hT hα p hp f =
      (algebraMap ℝ ℂ (α ^ (1 / p.toReal))) • (conformableLpIntervalIsometry hT hα p hp f) :=
  rfl

/-- Almost-everywhere formula $(U f)(s) = f(s^{1/\alpha})$ for the unscaled pullback on
$(0, T^\alpha)$. -/
theorem conformableLpIntervalUnscaled_ae_eq {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : ConformableLp ℂ p α (Set.Ioo 0 T)) :
    conformableLpIntervalUnscaled hT hα p hp f =ᵐ[volume.restrict (Set.Ioo 0 (T ^ α))]
      fun s ↦ f (s ^ (1 / α)) := by
  rw [conformableLpIntervalUnscaled_apply]
  have h1 := Lp.coeFn_smul (algebraMap ℝ ℂ (α ^ (1 / p.toReal)))
    (conformableLpIntervalIsometry hT hα p hp f)
  have h2 := conformableLpIntervalIsometry_ae_eq hT hα p hp f
  filter_upwards [h1, h2] with s hs1 hs2
  rw [hs1, Pi.smul_apply, algebraMap_smul, hs2, smul_smul, ← Real.rpow_add hα,
    add_neg_cancel, Real.rpow_zero, one_smul]

/-- Scaling identity for the unscaled pullback $(U f)(s) = f(s^{1/\alpha})$ on $(0, T)$:
$$\|U f\|_{L^p(0, T^\alpha)} = \alpha^{1/p} \|f\|_{p,\alpha}.$$ -/
theorem norm_conformableLpIntervalUnscaled {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : ConformableLp ℂ p α (Set.Ioo 0 T)) :
    ‖conformableLpIntervalUnscaled hT hα p hp f‖ = α ^ (1 / p.toReal) * ‖f‖ := by
  rw [conformableLpIntervalUnscaled_apply, algebraMap_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hα _), LinearIsometryEquiv.norm_map]

/-- **Counterexample (`Confshyon.tex:442-467`, `prop:isometry`)**: for $\alpha = 1/2$, $T = 1$,
$p = 1$, and $f \equiv 1$, the unscaled pullback $(U f)(s) = f(s^{1/\alpha}) \equiv 1$ satisfies
$\|U f\|_{L^1(0, 1)} = \int_0^1 |1|\,ds = 1$, whereas
$\|f\|_{1, 1/2} = \int_0^1 |1|\,t^{-1/2}\,dt = 2 \ne 1$, showing that the $\alpha^{-1/p}$
normalization is required for an isometric isomorphism when $\alpha \in (0, 1)$. -/
theorem prop_isometry_unscaled_counterexample :
    (∫ _ in Set.Ioo (0 : ℝ) 1, ‖(1 : ℂ)‖) = 1 ∧
      (∫ t in Set.Ioo (0 : ℝ) 1, ‖(1 : ℂ)‖ * t ^ ((1 / 2 : ℝ) - 1)) = 2 ∧
      (∫ _ in Set.Ioo (0 : ℝ) 1, ‖(1 : ℂ)‖) ≠
        (∫ t in Set.Ioo (0 : ℝ) 1, ‖(1 : ℂ)‖ * t ^ ((1 / 2 : ℝ) - 1)) := by
  have hint1 : (∫ _ in Set.Ioo (0 : ℝ) 1, ‖(1 : ℂ)‖) = 1 := by
    simp
  have hint2 : (∫ t in Set.Ioo (0 : ℝ) 1, ‖(1 : ℂ)‖ * t ^ ((1 / 2 : ℝ) - 1)) = 2 := by
    simp only [norm_one, one_mul]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num))]
    norm_num
  exact ⟨hint1, hint2, by linarith⟩

end FiniteIntervalIsometry

end Papers.arxiv_2601_04105
