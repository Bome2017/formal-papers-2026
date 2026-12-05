module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Virginie Ehrlacher,
   "Model order reduction for parametrized variational inequalities: application to crowd
   motion", arXiv:2605.04037, https://arxiv.org/abs/2605.04037. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CompleteElliptic.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hertz Contact Pressure Profiles, Complete Elliptic Overlap Integrals, and Gram Positivity

This module formalizes the foundational $L^2(\mathbb{R})$ inner-product calculus of Appendix A
of `arXiv:2605.04037`:

1. **Hertz shape and pressure profiles**: unit-normalized semi-elliptical shape functions
   $\varphi_u(r) = \sqrt{1 - r^2/u^2}\,\mathbf{1}_{\{|r| \le u\}}(r)$ and scaled contact pressure
   profiles $\lambda_{a,p}(r) = p\,\varphi_a(r)$, continuity, compact
   support, square-integrability, and canonical embedding `hertzShapeLp` into
   `Lp ℝ 2 (volume : Measure ℝ)`.
2. **Greedy Step 1**: exact $L^2(\mathbb{R})$ squared norm $\|\lambda_{a,p}\|_{L^2(\mathbb{R})}^2 =
   \frac{4 a p^2}{3}$ and unique first greedy parameter selection $\sigma_1^\star =
   (\overline{a}, \overline{p})$ with $\psi_1 = \lambda_{\overline{a}, \overline{p}}$.
3. **Overlap integral $J(u,v)$ and complete elliptic integral representation**: Definition of
   $J(u,v) = \langle \varphi_u, \varphi_v \rangle_{L^2(\mathbb{R})}$, interval-integral
   reduction, trigonometric form, closed-form representation in
   terms of `Real.completeEllipticK` and `Real.completeEllipticE`, and diagonal evaluation
   $J(u,u) = \frac{4u}{3}$.
4. **Linear independence in $L^2(\mathbb{R})$ and Gram matrix positive definiteness**: linear
   independence of $(\varphi_{\overline{a}}, \varphi_{\underline{a}})$ in `Lp ℝ 2 volume` for
   $0 < \underline{a} < \overline{a}$, positive definiteness of the Gram matrix $\mathbf{G}$, and
   strict Cauchy-Schwarz determinant inequality $\mathcal{A}\mathcal{B} - \mathcal{C}^2 > 0$.

## Main declarations

* `Papers.arxiv_2605_04037.hertzShape`, `Papers.arxiv_2605_04037.hertzPressure`,
  `Papers.arxiv_2605_04037.hertzShapeLp`, `Papers.arxiv_2605_04037.inner_hertzShapeLp`.
* `Papers.arxiv_2605_04037.integral_hertzPressure_sq`,
  `Papers.arxiv_2605_04037.hertzGreedyStep1_unique_maximizer`.
* `Papers.arxiv_2605_04037.hertzOverlapJ`,
  `Papers.arxiv_2605_04037.hertzOverlapJ_eq_intervalIntegral`,
  `Papers.arxiv_2605_04037.hertzOverlapJ_eq_trigIntegral`,
  `Papers.arxiv_2605_04037.hertzOverlapJ_eq_completeElliptic`,
  `Papers.arxiv_2605_04037.hertzOverlapJ_self`.
* `Papers.arxiv_2605_04037.hertzScalarA`, `Papers.arxiv_2605_04037.hertzScalarB`,
  `Papers.arxiv_2605_04037.hertzScalarC`, `Papers.arxiv_2605_04037.hertzScalarX`,
  `Papers.arxiv_2605_04037.hertzScalarY`, `Papers.arxiv_2605_04037.hertzGramMatrix`,
  `Papers.arxiv_2605_04037.linearIndependent_hertzShapeLp_pair`,
  `Papers.arxiv_2605_04037.posDef_hertzGramMatrix`,
  `Papers.arxiv_2605_04037.hertzGramDet_pos`.

## Source correspondence

* `paper.tex`, lines 971-1108 and 1247-1373.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Set intervalIntegral
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2605_04037

/-! ### Hertz shape and pressure profiles and $L^2(\mathbb{R})$ embedding -/

/-- Unit-height semi-elliptical Hertz shape profile
$\varphi_u(r) = \sqrt{1 - r^2 / u^2}\,\mathbf{1}_{\{|r| \le u\}}(r)$. -/
noncomputable def hertzShape (u r : ℝ) : ℝ :=
  if |r| ≤ u then Real.sqrt (1 - r ^ 2 / u ^ 2) else 0

lemma hertzShape_def (u r : ℝ) :
    hertzShape u r = if |r| ≤ u then Real.sqrt (1 - r ^ 2 / u ^ 2) else 0 := by rfl

/-- Scaled Hertz normal pressure profile $\lambda_{a,p}(r) = p\,\varphi_a(r)$. -/
noncomputable def hertzPressure (a p r : ℝ) : ℝ :=
  p * hertzShape a r

@[simp]
lemma hertzPressure_apply (a p r : ℝ) :
    hertzPressure a p r = p * hertzShape a r := by rfl

@[simp]
lemma hertzShape_neg (u r : ℝ) : hertzShape u (-r) = hertzShape u r := by
  simp [hertzShape_def]

lemma hertzShape_nonneg (u r : ℝ) : 0 ≤ hertzShape u r := by
  rw [hertzShape_def]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

lemma hertzShape_le_one (u r : ℝ) : hertzShape u r ≤ 1 := by
  rw [hertzShape_def]
  split_ifs
  · exact Real.sqrt_le_one.mpr (sub_le_self 1 (div_nonneg (sq_nonneg r) (sq_nonneg u)))
  · norm_num

lemma hertzShape_of_abs_le {u r : ℝ} (hr : |r| ≤ u) :
    hertzShape u r = Real.sqrt (1 - r ^ 2 / u ^ 2) := by
  simp [hertzShape_def, hr]

lemma hertzShape_of_lt_abs {u r : ℝ} (hr : u < |r|) : hertzShape u r = 0 := by
  simp [hertzShape_def, not_le.mpr hr]

@[simp]
lemma hertzShape_self {u : ℝ} (hu : 0 < u) : hertzShape u u = 0 := by
  rw [hertzShape_of_abs_le (by rw [abs_of_pos hu])]
  simp [hu.ne']

lemma hertzShape_neg_self {u : ℝ} (hu : 0 < u) : hertzShape u (-u) = 0 := by
  rw [hertzShape_neg, hertzShape_self hu]

lemma hertzShape_pos_of_abs_lt {u r : ℝ} (hr : |r| < u) : 0 < hertzShape u r := by
  have hu : 0 < u := (abs_nonneg r).trans_lt hr
  rw [hertzShape_of_abs_le hr.le]
  apply Real.sqrt_pos.mpr
  have hsq : r ^ 2 < u ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hu])
  have hdiv : r ^ 2 / u ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hu)).mpr hsq
  linarith

/-- For $u > 0$, `hertzShape u r` agrees globally on $\mathbb{R}$ with
$\sqrt{1 - r^2 / u^2}$ because `Real.sqrt` vanishes on non-positive inputs. -/
theorem hertzShape_eq_sqrt_of_pos {u : ℝ} (hu : 0 < u) (r : ℝ) :
    hertzShape u r = Real.sqrt (1 - r ^ 2 / u ^ 2) := by
  by_cases hr : |r| ≤ u
  · exact hertzShape_of_abs_le hr
  · push Not at hr
    rw [hertzShape_of_lt_abs hr]
    symm
    apply Real.sqrt_eq_zero_of_nonpos
    have hsq : u ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hu])
    have hdiv : 1 < r ^ 2 / u ^ 2 := (one_lt_div (sq_pos_of_pos hu)).mpr hsq
    linarith

/-- Continuity of $\varphi_u$ on $\mathbb{R}$ for $u > 0$. -/
theorem continuous_hertzShape {u : ℝ} (hu : 0 < u) : Continuous (hertzShape u) := by
  have heq : hertzShape u = fun r : ℝ ↦ Real.sqrt (1 - r ^ 2 / u ^ 2) :=
    funext (hertzShape_eq_sqrt_of_pos hu)
  rw [heq]
  fun_prop

/-- Continuity of $\lambda_{a,p}$ on $\mathbb{R}$ for $a > 0$. -/
theorem continuous_hertzPressure {a : ℝ} (ha : 0 < a) (p : ℝ) :
    Continuous (hertzPressure a p) :=
  continuous_const.mul (continuous_hertzShape ha)

/-- Compact support of $\varphi_u$ on $\mathbb{R}$. -/
theorem hasCompactSupport_hertzShape (u : ℝ) :
    HasCompactSupport (hertzShape u) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -u) (b := u)) ?_
  intro r hr
  rw [Function.mem_support] at hr
  have habs : |r| ≤ u := by
    by_contra hlt
    push Not at hlt
    exact hr (hertzShape_of_lt_abs hlt)
  exact abs_le.mp habs

/-- Square-integrability of $\varphi_u$ in $L^2(\mathbb{R})$ for $u > 0$. -/
theorem memLp_hertzShape {u : ℝ} (hu : 0 < u) :
    MemLp (hertzShape u) 2 (volume : Measure ℝ) :=
  (continuous_hertzShape hu).memLp_of_hasCompactSupport (hasCompactSupport_hertzShape u)

/-- Square-integrability of $\lambda_{a,p}$ in $L^2(\mathbb{R})$ for $a > 0$. -/
theorem memLp_hertzPressure {a : ℝ} (ha : 0 < a) (p : ℝ) :
    MemLp (hertzPressure a p) 2 (volume : Measure ℝ) :=
  (memLp_hertzShape ha).const_mul p

/-- Canonical representation of $\varphi_u$ as an element of the Hilbert space
$L^2(\mathbb{R}) = \mathrm{Lp}\,\mathbb{R}\,2\,\mathrm{volume}$. -/
noncomputable def hertzShapeLp (u : ℝ) (hu : 0 < u) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_hertzShape hu).toLp (hertzShape u)

/-- Canonical representation of $\lambda_{a,p}$ in $L^2(\mathbb{R})$. -/
noncomputable def hertzPressureLp (a : ℝ) (ha : 0 < a) (p : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_hertzPressure ha p).toLp (hertzPressure a p)

lemma hertzPressureLp_eq_smul (a : ℝ) (ha : 0 < a) (p : ℝ) :
    hertzPressureLp a ha p = p • hertzShapeLp a ha := by
  ext1
  have h1 : ∀ᵐ r : ℝ ∂volume, hertzPressureLp a ha p r = hertzPressure a p r :=
    (memLp_hertzPressure ha p).coeFn_toLp
  have h2 : ∀ᵐ r : ℝ ∂volume, (p • hertzShapeLp a ha) r = p * hertzShapeLp a ha r := by
    filter_upwards [Lp.coeFn_smul p (hertzShapeLp a ha)] with r hr
    simpa [smul_eq_mul] using hr
  have h3 : ∀ᵐ r : ℝ ∂volume, hertzShapeLp a ha r = hertzShape a r :=
    (memLp_hertzShape ha).coeFn_toLp
  filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
  rw [hr1, hr2, hr3, hertzPressure_apply]

/-! ### Overlap integral $J(u,v)$, Greedy Step 1, and complete elliptic representation -/

/-- Overlap integral $J(u,v) := \langle \varphi_u, \varphi_v \rangle_{L^2(\mathbb{R})} =
\int_{\mathbb{R}} \varphi_u(r)\,\varphi_v(r)\,\mathrm{d}r$. -/
noncomputable def hertzOverlapJ (u v : ℝ) : ℝ :=
  ∫ r : ℝ, hertzShape u r * hertzShape v r

lemma hertzOverlapJ_def (u v : ℝ) :
    hertzOverlapJ u v = ∫ r : ℝ, hertzShape u r * hertzShape v r := by rfl

lemma hertzOverlapJ_comm (u v : ℝ) : hertzOverlapJ u v = hertzOverlapJ v u := by
  simp only [hertzOverlapJ_def, mul_comm]

/-- The Hilbert inner product of `hertzShapeLp u` and `hertzShapeLp v` in $L^2(\mathbb{R})$
equals `hertzOverlapJ u v`. -/
theorem inner_hertzShapeLp {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ⟪hertzShapeLp u hu, hertzShapeLp v hv⟫_ℝ = hertzOverlapJ u v := by
  rw [L2.inner_def, hertzOverlapJ_def]
  have hru_ae : ∀ᵐ r : ℝ ∂volume, hertzShapeLp u hu r = hertzShape u r :=
    (memLp_hertzShape hu).coeFn_toLp
  have hrv_ae : ∀ᵐ r : ℝ ∂volume, hertzShapeLp v hv r = hertzShape v r :=
    (memLp_hertzShape hv).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hru_ae, hrv_ae] with r hru hrv
  simp only [RCLike.inner_apply, conj_trivial, hru, hrv]
  ring

/-- Reduction of $J(u,v)$ for $0 < u \le v$ to the compact interval $[-u, u]$. -/
theorem hertzOverlapJ_eq_intervalIntegral {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    hertzOverlapJ u v =
      ∫ r in (-u)..u, Real.sqrt (1 - r ^ 2 / u ^ 2) * Real.sqrt (1 - r ^ 2 / v ^ 2) := by
  rw [hertzOverlapJ_def]
  have hsupp : ∀ r : ℝ, r ∉ Set.Ioc (-u) u → hertzShape u r * hertzShape v r = 0 := by
    intro r hr
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hr
    rcases hr with hr_le | hr_gt
    · rcases eq_or_lt_of_le hr_le with rfl | hlt
      · simp [hertzShape_neg_self hu]
      · have habs : u < |r| := by
          rw [abs_of_neg (by linarith)]
          linarith
        simp [hertzShape_of_lt_abs habs]
    · have habs : u < |r| := hr_gt.trans_le (le_abs_self r)
      simp [hertzShape_of_lt_abs habs]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (μ := volume) (by linarith)]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr ↦ ?_)
  rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hr
  have habs_u : |r| ≤ u := abs_le.mpr ⟨by linarith, hr.2⟩
  have habs_v : |r| ≤ v := habs_u.trans huv
  rw [hertzShape_of_abs_le habs_u, hertzShape_of_abs_le habs_v]

/-- Even-symmetry reduction $J(u,v) = 2 \int_0^u \varphi_u(r)\,\varphi_v(r)\,\mathrm{d}r$ for
$0 < u \le v$. -/
theorem hertzOverlapJ_eq_two_mul_integral_Icc {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    hertzOverlapJ u v =
      2 * ∫ r in (0 : ℝ)..u, Real.sqrt (1 - r ^ 2 / u ^ 2) * Real.sqrt (1 - r ^ 2 / v ^ 2) := by
  rw [hertzOverlapJ_eq_intervalIntegral hu huv]
  let f : ℝ → ℝ := fun r ↦ Real.sqrt (1 - r ^ 2 / u ^ 2) * Real.sqrt (1 - r ^ 2 / v ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (-u) 0)
    (hf_cont.intervalIntegrable (μ := volume) 0 u)
  have hneg : ∫ r in (-u)..(0 : ℝ), f r = ∫ r in (0 : ℝ)..u, f r := by
    simpa [f, neg_sq] using (intervalIntegral.integral_comp_neg f (a := 0) (b := u)).symm
  change ∫ r in (-u)..u, f r = 2 * ∫ r in (0 : ℝ)..u, f r
  linarith [hsplit, hneg]

/-- Diagonal evaluation $J(u,u) = \frac{4u}{3}$ for $u > 0$. -/
theorem hertzOverlapJ_self {u : ℝ} (hu : 0 < u) :
    hertzOverlapJ u u = 4 * u / 3 := by
  rw [hertzOverlapJ_eq_intervalIntegral hu le_rfl]
  have hcongr : ∫ r in (-u)..u,
      Real.sqrt (1 - r ^ 2 / u ^ 2) * Real.sqrt (1 - r ^ 2 / u ^ 2) =
      ∫ r in (-u)..u, (1 - r ^ 2 / u ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hr
    have habs : |r| ≤ u := abs_le.mpr hr
    have hsq : r ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hu])
    have hnn : 0 ≤ 1 - r ^ 2 / u ^ 2 :=
      sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hu)).mpr hsq)
    exact Real.mul_self_sqrt hnn
  rw [hcongr]
  let F : ℝ → ℝ := fun r ↦ r - r ^ 3 / (3 * u ^ 2)
  have hderiv : ∀ r ∈ Set.uIcc (-u) u, HasDerivAt F (1 - r ^ 2 / u ^ 2) r := by
    intro r _
    have hd1 : HasDerivAt (fun x : ℝ ↦ x) 1 r := hasDerivAt_id r
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / (3 * u ^ 2)) (3 * r ^ 2 / (3 * u ^ 2)) r := by
      simpa using (hasDerivAt_pow 3 r).div_const (3 * u ^ 2)
    convert hd1.sub hd2 using 1
    field_simp [hu.ne']
  have hint : IntervalIntegrable (fun r : ℝ ↦ 1 - r ^ 2 / u ^ 2) volume (-u) u :=
    (by fun_prop : Continuous fun r : ℝ ↦ 1 - r ^ 2 / u ^ 2).intervalIntegrable (-u) u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  field_simp [hu.ne']
  ring

/-- Squared $L^2(\mathbb{R})$ norm identity $\|\lambda_{a,p}\|_{L^2(\mathbb{R})}^2 =
\frac{4 a p^2}{3}$ for $a > 0$. -/
theorem integral_hertzPressure_sq {a : ℝ} (ha : 0 < a) (p : ℝ) :
    (∫ r : ℝ, hertzPressure a p r ^ 2) = 4 * a * p ^ 2 / 3 := by
  have heq : (fun r : ℝ ↦ hertzPressure a p r ^ 2) =
      fun r : ℝ ↦ p ^ 2 * (hertzShape a r * hertzShape a r) := by
    ext r
    simp only [hertzPressure_apply]
    ring
  rw [heq, MeasureTheory.integral_const_mul, ← hertzOverlapJ_def, hertzOverlapJ_self ha]
  ring

/-- Greedy Step 1 unique parameter selection: on $\mathcal{S} = [\underline{a}, \overline{a}] \times
[\underline{p}, \overline{p}]$ with $0 < \underline{a} < \overline{a}$, $0 \le \underline{p} \le
\overline{p}$, and $0 < \overline{p}$, the upper-endpoint parameter
$\sigma_1^\star = (\overline{a}, \overline{p})$ belongs to $\mathcal{S}$ and uniquely maximizes
$\|\lambda_{a,p}\|_{L^2(\mathbb{R})}^2$ over $(a, p) \in \mathcal{S}$. -/
theorem hertzGreedyStep1_unique_maximizer {aMin aMax pMin pMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMin : 0 ≤ pMin) (hpLe : pMin ≤ pMax)
    (hpMax : 0 < pMax) :
    (aMax, pMax) ∈ Set.Icc aMin aMax ×ˢ Set.Icc pMin pMax ∧
      ∀ a ∈ Set.Icc aMin aMax, ∀ p ∈ Set.Icc pMin pMax,
        (∫ r : ℝ, hertzPressure a p r ^ 2) ≤ (∫ r : ℝ, hertzPressure aMax pMax r ^ 2) ∧
          ((∫ r : ℝ, hertzPressure a p r ^ 2) = (∫ r : ℝ, hertzPressure aMax pMax r ^ 2) ↔
            (a, p) = (aMax, pMax)) := by
  refine ⟨⟨⟨haLt.le, le_rfl⟩, ⟨hpLe, le_rfl⟩⟩, fun a ha p hp ↦ ?_⟩
  have ha_pos : 0 < a := haMin.trans_le ha.1
  have haMax_pos : 0 < aMax := haMin.trans haLt
  rw [integral_hertzPressure_sq ha_pos p, integral_hertzPressure_sq haMax_pos pMax]
  have hp_nn : 0 ≤ p := hpMin.trans hp.1
  have hp_sq_le : p ^ 2 ≤ pMax ^ 2 := sq_le_sq' (by linarith) hp.2
  have hle : 4 * a * p ^ 2 / 3 ≤ 4 * aMax * pMax ^ 2 / 3 := by
    have h1 : a * p ^ 2 ≤ aMax * p ^ 2 := mul_le_mul_of_nonneg_right ha.2 (sq_nonneg p)
    have h2 : aMax * p ^ 2 ≤ aMax * pMax ^ 2 := mul_le_mul_of_nonneg_left hp_sq_le haMax_pos.le
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hap : a * p ^ 2 = aMax * pMax ^ 2 := by linarith
    have hp_eq : p = pMax := by
      by_contra hne
      have hp_lt : p < pMax := lt_of_le_of_ne hp.2 hne
      have hp_sq_lt : p ^ 2 < pMax ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg hp_nn, abs_of_pos hpMax])
      have h1 : a * p ^ 2 ≤ aMax * p ^ 2 := mul_le_mul_of_nonneg_right ha.2 (sq_nonneg p)
      have h2 : aMax * p ^ 2 < aMax * pMax ^ 2 := mul_lt_mul_of_pos_left hp_sq_lt haMax_pos
      linarith
    subst hp_eq
    have ha_eq : a = aMax := by nlinarith [sq_pos_of_pos hpMax]
    exact Prod.ext ha_eq rfl
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Trigonometric integral representation of $J(u,v)$:
$J(u,v) = 2 u \int_0^{\pi/2} \cos^2\theta\,\sqrt{1 - (u/v)^2 \sin^2\theta}\,\mathrm{d}\theta$
for $0 < u \le v$. -/
theorem hertzOverlapJ_eq_trigIntegral {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    hertzOverlapJ u v =
      2 * u * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ 2 * Real.sqrt (1 - (u / v) ^ 2 * Real.sin θ ^ 2) := by
  rw [hertzOverlapJ_eq_two_mul_integral_Icc hu huv]
  let g : ℝ → ℝ := fun θ ↦ u * Real.sin θ
  let g' : ℝ → ℝ := fun θ ↦ u * Real.cos θ
  let f : ℝ → ℝ := fun r ↦ Real.sqrt (1 - r ^ 2 / u ^ 2) * Real.sqrt (1 - r ^ 2 / v ^ 2)
  have hg : ∀ θ ∈ Set.uIcc 0 (Real.pi / 2), HasDerivAt g (g' θ) θ :=
    fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul u
  have hg'_cont : ContinuousOn g' (Set.uIcc 0 (Real.pi / 2)) :=
    (continuous_const.mul Real.continuous_cos).continuousOn
  have hf_cont : Continuous f := by fun_prop
  have hsub : (∫ θ in (0 : ℝ)..(Real.pi / 2), f (g θ) * g' θ) = ∫ r in g 0..g (Real.pi / 2), f r :=
    intervalIntegral.integral_comp_mul_deriv hg hg'_cont hf_cont
  have hg0 : g 0 = 0 := by simp [g]
  have hgpi : g (Real.pi / 2) = u := by simp [g]
  rw [hg0, hgpi] at hsub
  change 2 * ∫ r in (0 : ℝ)..u, f r = _
  rw [← hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by positivity), Set.mem_Icc] at hθ
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ.2⟩
  have h1 : 1 - (u * Real.sin θ) ^ 2 / u ^ 2 = Real.cos θ ^ 2 := by
    have hdiv : (u * Real.sin θ) ^ 2 / u ^ 2 = Real.sin θ ^ 2 := by
      field_simp [hu.ne']
    rw [hdiv, Real.cos_sq']
  have h2 : (u * Real.sin θ) ^ 2 / v ^ 2 = (u / v) ^ 2 * Real.sin θ ^ 2 := by ring
  dsimp [f, g, g']
  rw [h1, Real.sqrt_sq hcos_nn, h2]
  ring

private lemma sq_lt_one_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : ρ ^ 2 < 1 := by
  have ⟨h1, h2⟩ := abs_lt.mp hρ
  nlinarith

private lemma hasDerivAt_ellipticAux {ρ : ℝ} (hρ : |ρ| < 1) (θ : ℝ) :
    let w : ℝ := 1 - ρ ^ 2 * Real.sin θ ^ 2
    HasDerivAt (fun t ↦ Real.sin t * Real.cos t * Real.sqrt (1 - ρ ^ 2 * Real.sin t ^ 2))
      (((Real.cos θ ^ 2 - Real.sin θ ^ 2) * w - ρ ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2) /
        Real.sqrt w) θ := by
  intro w
  have hw_pos : 0 < w := by
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hρ2 : ρ ^ 2 < 1 := sq_lt_one_of_abs_lt_one hρ
    nlinarith [sq_nonneg ρ, sq_nonneg (Real.sin θ)]
  have hsc : HasDerivAt (fun t ↦ Real.sin t * Real.cos t)
      (Real.cos θ ^ 2 - Real.sin θ ^ 2) θ := by
    convert (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ) using 1
    ring
  have hsin2 : HasDerivAt (fun t ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    convert (Real.hasDerivAt_sin θ).pow 2 using 1
    norm_num
  have hinner : HasDerivAt (fun t ↦ 1 - ρ ^ 2 * Real.sin t ^ 2)
      (-(2 * ρ ^ 2 * Real.sin θ * Real.cos θ)) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).sub (hsin2.const_mul (ρ ^ 2)) using 1
    ring
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (1 - ρ ^ 2 * Real.sin t ^ 2))
      ((1 / (2 * Real.sqrt w)) * (-(2 * ρ ^ 2 * Real.sin θ * Real.cos θ))) θ :=
    (Real.hasDerivAt_sqrt hw_pos.ne').comp θ hinner
  convert hsc.mul hsqrt using 1
  have hsqrt_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw_pos.le
  have hw_def : Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) = Real.sqrt w := rfl
  rw [hw_def]
  field_simp [hsqrt_pos.ne']
  rw [hsq]
  ring

lemma integral_ellipticAux_deriv_eq_zero {ρ : ℝ} (hρ : |ρ| < 1) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      (((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (1 - ρ ^ 2 * Real.sin θ ^ 2) -
          ρ ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2) /
        Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2))) = 0 := by
  have hw_pos : ∀ θ : ℝ, 0 < 1 - ρ ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hρ2 : ρ ^ 2 < 1 := sq_lt_one_of_abs_lt_one hρ
    nlinarith [sq_nonneg ρ]
  have hcont : Continuous fun θ : ℝ ↦
      (((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (1 - ρ ^ 2 * Real.sin θ ^ 2) -
          ρ ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2) /
        Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_
    exact (Real.sqrt_pos.mpr (hw_pos θ)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_ellipticAux hρ θ) (hcont.intervalIntegrable 0 (Real.pi / 2))]
  simp

/-- Complete elliptic integral closed form of $J(u,v)$: for all $0 < u \le v$ with
$\rho = u / v \in (0, 1]$,
$$J(u,v) = \frac{2u}{3\rho^2}\Bigl[(\rho^2 - 1)\,K(\rho) + (\rho^2 + 1)\,E(\rho)\Bigr].$$ -/
theorem hertzOverlapJ_eq_completeElliptic {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    let ρ : ℝ := u / v
    hertzOverlapJ u v =
      (2 * u / (3 * ρ ^ 2)) *
        ((ρ ^ 2 - 1) * Real.completeEllipticK ρ +
          (ρ ^ 2 + 1) * Real.completeEllipticE ρ) := by
  intro ρ
  have hv : 0 < v := hu.trans_le huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · have hρ1 : ρ = 1 := div_self hu.ne'
    have hE1 : Real.completeEllipticE 1 = 1 := by
      rw [Real.completeEllipticE_def]
      have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - 1 ^ 2 * Real.sin θ ^ 2) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le (by positivity), Set.mem_Icc] at hθ
        have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ.2⟩
        rw [one_pow, one_mul, ← Real.cos_sq', Real.sqrt_sq hcos]
      rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    rw [hertzOverlapJ_self hu, hρ1, hE1]
    ring
  · have hρ_pos : 0 < ρ := div_pos hu hv
    have hρ_lt_one : ρ < 1 := (div_lt_one hv).mpr hlt
    have hρ_abs : |ρ| < 1 := by rwa [abs_of_pos hρ_pos]
    have hw_pos : ∀ θ : ℝ, 0 < 1 - ρ ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
      have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hρ2 : ρ ^ 2 < 1 := sq_lt_one_of_abs_lt_one hρ_abs
      nlinarith [sq_nonneg ρ]
    let fK : ℝ → ℝ := fun θ ↦ (Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2))⁻¹
    let fE : ℝ → ℝ := fun θ ↦ Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)
    let fD : ℝ → ℝ := fun θ ↦
      (((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (1 - ρ ^ 2 * Real.sin θ ^ 2) -
          ρ ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2) /
        Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2))
    have hfK_int : IntervalIntegrable fK volume 0 (Real.pi / 2) :=
      (Continuous.inv₀ (by fun_prop) fun θ ↦ (Real.sqrt_pos.mpr (hw_pos θ)).ne').intervalIntegrable
        0 (Real.pi / 2)
    have hfE_int : IntervalIntegrable fE volume 0 (Real.pi / 2) :=
      (by fun_prop : Continuous fE).intervalIntegrable 0 (Real.pi / 2)
    have hfD_int : IntervalIntegrable fD volume 0 (Real.pi / 2) :=
      (Continuous.div (by fun_prop) (by fun_prop)
        fun θ ↦ (Real.sqrt_pos.mpr (hw_pos θ)).ne').intervalIntegrable 0 (Real.pi / 2)
    have hpt : ∀ θ : ℝ,
        3 * ρ ^ 2 * (Real.cos θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)) =
          (ρ ^ 2 - 1) * fK θ + (ρ ^ 2 + 1) * fE θ + ρ ^ 2 * fD θ := by
      intro θ
      dsimp [fK, fE, fD]
      set S := Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr (hw_pos θ)
      have hS2 : S ^ 2 = 1 - ρ ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt (hw_pos θ).le
      have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
      field_simp [hS_pos.ne']
      rw [hS2, hcos2]
      ring
    have hint_id :
        3 * ρ ^ 2 * (∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.cos θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2)) =
        (ρ ^ 2 - 1) * Real.completeEllipticK ρ + (ρ ^ 2 + 1) * Real.completeEllipticE ρ := by
      rw [← intervalIntegral.integral_const_mul]
      simp_rw [hpt]
      rw [intervalIntegral.integral_add ((hfK_int.const_mul _).add (hfE_int.const_mul _))
        (hfD_int.const_mul _),
        intervalIntegral.integral_add (hfK_int.const_mul _) (hfE_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_ellipticAux_deriv_eq_zero hρ_abs,
        mul_zero, add_zero, ← Real.completeEllipticK_def, ← Real.completeEllipticE_def]
    rw [hertzOverlapJ_eq_trigIntegral hu huv]
    change 2 * u * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cos θ ^ 2 * Real.sqrt (1 - ρ ^ 2 * Real.sin θ ^ 2) = _
    have hρ2_ne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ_pos.ne'
    field_simp [hρ2_ne]
    linarith [hint_id]

/-! ### Scalar overlap quantities and Gram matrix positive definiteness (`lem:gram`) -/

/-- Scalar quantity $\mathcal{A}(\overline{a}) := \|\varphi_{\overline{a}}\|_{L^2(\mathbb{R})}^2 =
\frac{4\overline{a}}{3}$. -/
noncomputable def hertzScalarA (aMax : ℝ) : ℝ :=
  4 * aMax / 3

@[simp]
lemma hertzScalarA_apply (aMax : ℝ) : hertzScalarA aMax = 4 * aMax / 3 := by rfl

/-- Scalar quantity $\mathcal{B}(\underline{a}) := \|\varphi_{\underline{a}}\|_{L^2(\mathbb{R})}^2 =
\frac{4\underline{a}}{3}$. -/
noncomputable def hertzScalarB (aMin : ℝ) : ℝ :=
  4 * aMin / 3

@[simp]
lemma hertzScalarB_apply (aMin : ℝ) : hertzScalarB aMin = 4 * aMin / 3 := by rfl

/-- Cross inner-product scalar $\mathcal{C}(\underline{a}, \overline{a}) :=
J(\underline{a}, \overline{a})$. -/
noncomputable def hertzScalarC (aMin aMax : ℝ) : ℝ :=
  hertzOverlapJ aMin aMax

lemma hertzScalarC_def (aMin aMax : ℝ) :
    hertzScalarC aMin aMax = hertzOverlapJ aMin aMax := by rfl

/-- Shape-to-upper-basis overlap $\mathcal{X}_{\overline{a}}(a) := J(a, \overline{a})$. -/
noncomputable def hertzScalarX (aMax a : ℝ) : ℝ :=
  hertzOverlapJ a aMax

lemma hertzScalarX_def (aMax a : ℝ) :
    hertzScalarX aMax a = hertzOverlapJ a aMax := by rfl

/-- Lower-basis-to-shape overlap $\mathcal{Y}_{\underline{a}}(a) := J(\underline{a}, a)$. -/
noncomputable def hertzScalarY (aMin a : ℝ) : ℝ :=
  hertzOverlapJ aMin a

lemma hertzScalarY_def (aMin a : ℝ) :
    hertzScalarY aMin a = hertzOverlapJ aMin a := by rfl

/-- Two-by-two Gram matrix $\mathbf{G} = \overline{p}^2 \begin{pmatrix} \mathcal{A} & \mathcal{C} \\
\mathcal{C} & \mathcal{B} \end{pmatrix}$ of $(\psi_1, \psi_2) =
(\overline{p}\varphi_{\overline{a}}, \overline{p}\varphi_{\underline{a}})$. -/
noncomputable def hertzGramMatrix (aMin aMax pMax : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pMax ^ 2 • Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then hertzScalarA aMax else hertzScalarC aMin aMax
    else
      if j = 0 then hertzScalarC aMin aMax else hertzScalarB aMin

lemma hertzGramMatrix_def (aMin aMax pMax : ℝ) :
    hertzGramMatrix aMin aMax pMax =
      pMax ^ 2 • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then hertzScalarA aMax else hertzScalarC aMin aMax
        else
          if j = 0 then hertzScalarC aMin aMax else hertzScalarB aMin := by rfl

/-- Quadratic form identity $c^T \mathbf{G} c =
\|c_0 \overline{p}\varphi_{\overline{a}} + c_1 \overline{p}\varphi_{\underline{a}}\|_{L^2}^2$. -/
theorem dotProduct_hertzGramMatrix_mulVec {aMin aMax : ℝ} (haMin : 0 < aMin) (haLt : aMin < aMax)
    (pMax : ℝ) (c : Fin 2 → ℝ) :
    c ⬝ᵥ (hertzGramMatrix aMin aMax pMax *ᵥ c) =
      ∫ r : ℝ, (c 0 * hertzPressure aMax pMax r + c 1 * hertzPressure aMin pMax r) ^ 2 := by
  have haMax : 0 < aMax := haMin.trans haLt
  have hint1 : Integrable (fun r ↦ hertzShape aMax r * hertzShape aMax r) volume :=
    (memLp_hertzShape haMax).integrable_mul (memLp_hertzShape haMax)
  have hint2 : Integrable (fun r ↦ hertzShape aMin r * hertzShape aMax r) volume :=
    (memLp_hertzShape haMin).integrable_mul (memLp_hertzShape haMax)
  have hint3 : Integrable (fun r ↦ hertzShape aMin r * hertzShape aMin r) volume :=
    (memLp_hertzShape haMin).integrable_mul (memLp_hertzShape haMin)
  let f1 : ℝ → ℝ := fun r ↦ (c 0 ^ 2 * pMax ^ 2) * (hertzShape aMax r * hertzShape aMax r)
  let f2 : ℝ → ℝ := fun r ↦ (2 * c 0 * c 1 * pMax ^ 2) * (hertzShape aMin r * hertzShape aMax r)
  let f3 : ℝ → ℝ := fun r ↦ (c 1 ^ 2 * pMax ^ 2) * (hertzShape aMin r * hertzShape aMin r)
  have hf1 : Integrable f1 volume := hint1.const_mul _
  have hf2 : Integrable f2 volume := hint2.const_mul _
  have hf3 : Integrable f3 volume := hint3.const_mul _
  have hexp :
      (fun r : ℝ ↦ (c 0 * hertzPressure aMax pMax r + c 1 * hertzPressure aMin pMax r) ^ 2) =
      fun r : ℝ ↦ ((f1 + f2) r) + f3 r := by
    ext r
    dsimp [f1, f2, f3]
    simp only [hertzPressure_apply]
    ring
  rw [hexp, MeasureTheory.integral_add (hf1.add hf2) hf3]
  have hf12 : (∫ r : ℝ, (f1 + f2) r) = (∫ r : ℝ, f1 r) + ∫ r : ℝ, f2 r :=
    MeasureTheory.integral_add hf1 hf2
  rw [hf12]
  dsimp [f1, f2, f3]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, ← hertzOverlapJ_def, ← hertzOverlapJ_def,
    ← hertzOverlapJ_def, hertzOverlapJ_self haMax, hertzOverlapJ_self haMin]
  have hG00 : hertzGramMatrix aMin aMax pMax 0 0 = pMax ^ 2 * (4 * aMax / 3) := by
    simp [hertzGramMatrix_def, hertzScalarA_apply]
  have hG01 : hertzGramMatrix aMin aMax pMax 0 1 = pMax ^ 2 * hertzOverlapJ aMin aMax := by
    simp [hertzGramMatrix_def, hertzScalarC_def]
  have hG10 : hertzGramMatrix aMin aMax pMax 1 0 = pMax ^ 2 * hertzOverlapJ aMin aMax := by
    simp [hertzGramMatrix_def, hertzScalarC_def]
  have hG11 : hertzGramMatrix aMin aMax pMax 1 1 = pMax ^ 2 * (4 * aMin / 3) := by
    simp [hertzGramMatrix_def, hertzScalarB_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hG00, hG01, hG10, hG11]
  ring

private lemma quadratic_integral_pos_of_ne_zero {aMin aMax pMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax)
    {c : Fin 2 → ℝ} (hc : c ≠ 0) :
    0 < ∫ r : ℝ, (c 0 * hertzPressure aMax pMax r + c 1 * hertzPressure aMin pMax r) ^ 2 := by
  have haMax : 0 < aMax := haMin.trans haLt
  let g : ℝ → ℝ := fun r ↦ (c 0 * hertzPressure aMax pMax r + c 1 * hertzPressure aMin pMax r) ^ 2
  have hg_cont : Continuous g := by
    dsimp [g]
    exact ((continuous_const.mul (continuous_hertzPressure haMax pMax)).add
      (continuous_const.mul (continuous_hertzPressure haMin pMax))).pow 2
  have hg_int : Integrable g volume := by
    have h1 : MemLp (fun r ↦ c 0 * hertzPressure aMax pMax r) 2 volume :=
      (memLp_hertzPressure haMax pMax).const_mul (c 0)
    have h2 : MemLp (fun r ↦ c 1 * hertzPressure aMin pMax r) 2 volume :=
      (memLp_hertzPressure haMin pMax).const_mul (c 1)
    simpa [g, sq] using (h1.add h2).integrable_sq
  have hg_nn : ∀ r : ℝ, 0 ≤ g r := fun r ↦ sq_nonneg _
  have hex_pos : ∃ r₀ : ℝ, 0 < g r₀ := by
    by_cases hc0 : c 0 = 0
    · have hc1 : c 1 ≠ 0 := by
        intro hc1
        apply hc
        ext i
        fin_cases i <;> assumption
      refine ⟨0, sq_pos_of_ne_zero ?_⟩
      have h0_max : hertzShape aMax 0 = 1 := by simp [hertzShape_def, haMax.le]
      have h0_min : hertzShape aMin 0 = 1 := by simp [hertzShape_def, haMin.le]
      simp [hc0, hertzPressure_apply, h0_min, hc1, hpMax.ne']
    · let r₀ : ℝ := (aMin + aMax) / 2
      have hr₀_gt : aMin < r₀ := by dsimp [r₀]; linarith
      have hr₀_lt : r₀ < aMax := by dsimp [r₀]; linarith
      have hr₀_pos : 0 < r₀ := haMin.trans hr₀_gt
      have hmin_zero : hertzShape aMin r₀ = 0 :=
        hertzShape_of_lt_abs (by rwa [abs_of_pos hr₀_pos])
      have hmax_pos : 0 < hertzShape aMax r₀ :=
        hertzShape_pos_of_abs_lt (by rwa [abs_of_pos hr₀_pos])
      refine ⟨r₀, sq_pos_of_ne_zero ?_⟩
      simp only [hertzPressure_apply, hmin_zero, mul_zero, add_zero]
      exact mul_ne_zero hc0 (mul_ne_zero hpMax.ne' hmax_pos.ne')
  obtain ⟨r₀, hr₀⟩ := hex_pos
  exact (integral_pos_iff_support_of_nonneg hg_nn hg_int).mpr
    ((hg_cont.isOpen_support).measure_pos volume ⟨r₀, ne_of_gt hr₀⟩)

/-- Linear independence of $(\varphi_{\overline{a}}, \varphi_{\underline{a}})$ in $L^2(\mathbb{R})$
for $0 < \underline{a} < \overline{a}$. -/
theorem linearIndependent_hertzShapeLp_pair {aMin aMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) :
    LinearIndependent ℝ ![hertzShapeLp aMax (haMin.trans haLt), hertzShapeLp aMin haMin] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hnorm : ‖c 0 • hertzShapeLp aMax (haMin.trans haLt) +
      c 1 • hertzShapeLp aMin haMin‖ ^ 2 = 0 := by
    have hsum : c 0 • hertzShapeLp aMax (haMin.trans haLt) +
        c 1 • hertzShapeLp aMin haMin = 0 := by
      simpa [Fin.sum_univ_two] using hc
    simp [hsum]
  have hint_zero :
      (∫ r : ℝ, (c 0 * hertzPressure aMax 1 r + c 1 * hertzPressure aMin 1 r) ^ 2) = 0 := by
    let v := c 0 • hertzShapeLp aMax (haMin.trans haLt) + c 1 • hertzShapeLp aMin haMin
    have hv_inner : ⟪v, v⟫_ℝ = 0 := by
      rw [real_inner_self_eq_norm_sq, hnorm]
    rw [L2.inner_def] at hv_inner
    rw [← hv_inner]
    have hmax_ae : ∀ᵐ r : ℝ ∂volume,
        hertzShapeLp aMax (haMin.trans haLt) r = hertzShape aMax r :=
      (memLp_hertzShape (haMin.trans haLt)).coeFn_toLp
    have hmin_ae : ∀ᵐ r : ℝ ∂volume, hertzShapeLp aMin haMin r = hertzShape aMin r :=
      (memLp_hertzShape haMin).coeFn_toLp
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (c 0 • hertzShapeLp aMax (haMin.trans haLt))
        (c 1 • hertzShapeLp aMin haMin),
      Lp.coeFn_smul (c 0) (hertzShapeLp aMax (haMin.trans haLt)),
      Lp.coeFn_smul (c 1) (hertzShapeLp aMin haMin), hmax_ae, hmin_ae]
      with r hadd hs0 hs1 hmax hmin
    have hv_eq : v r = c 0 * hertzShape aMax r + c 1 * hertzShape aMin r := by
      change (c 0 • hertzShapeLp aMax (haMin.trans haLt) +
        c 1 • hertzShapeLp aMin haMin) r = _
      rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hmax, hmin,
        smul_eq_mul, smul_eq_mul]
    simp only [RCLike.inner_apply, conj_trivial, hv_eq, hertzPressure_apply, one_mul, sq]
  by_contra hne
  have hc_ne : c ≠ 0 := fun h0 ↦ hne (fun i ↦ by simp [h0])
  have hpos := quadratic_integral_pos_of_ne_zero haMin haLt one_pos hc_ne
  linarith

/-- Positive definiteness of the Hertz Gram matrix $\mathbf{G}$ for $0 < \underline{a} <
\overline{a}$ and $\overline{p} > 0$. -/
theorem posDef_hertzGramMatrix {aMin aMax pMax : ℝ}
    (haMin : 0 < aMin) (haLt : aMin < aMax) (hpMax : 0 < pMax) :
    (hertzGramMatrix aMin aMax pMax).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hertzGramMatrix_def, Matrix.conjTranspose_apply]
  · simp only [star_trivial]
    rw [dotProduct_hertzGramMatrix_mulVec haMin haLt pMax c]
    exact quadratic_integral_pos_of_ne_zero haMin haLt hpMax hc

/-- Strict positivity of the normalized Gram determinant
$\mathcal{A}\mathcal{B} - \mathcal{C}^2 > 0$ for $0 < \underline{a} < \overline{a}$. -/
theorem hertzGramDet_pos {aMin aMax : ℝ} (haMin : 0 < aMin) (haLt : aMin < aMax) :
    0 < hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2 := by
  have hpd := posDef_hertzGramMatrix haMin haLt one_pos
  have hdet_pos : 0 < (hertzGramMatrix aMin aMax 1).det := hpd.det_pos
  have hdet_eq : (hertzGramMatrix aMin aMax 1).det =
      hertzScalarA aMax * hertzScalarB aMin - hertzScalarC aMin aMax ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [hertzGramMatrix_def, sq]
  linarith

end Papers.arxiv_2605_04037
