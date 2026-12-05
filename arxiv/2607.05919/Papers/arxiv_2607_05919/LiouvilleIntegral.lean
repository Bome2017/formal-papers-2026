/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Papers.arxiv_2607_05919.AllenCahn
public import Papers.arxiv_2607_05919.CoulombKernel
public import Papers.arxiv_2607_05919.Defs
public import Papers.arxiv_2607_05919.RadialSuperSolutions
public import Papers.arxiv_2607_05919.SuperSolutions

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Integral Liouville Theorem, Coulomb HLS Inequality, and Non-Attainment (`§1`, `§6`)

This module establishes the integral-equation Liouville theorem, the modified Coulomb
Hardy–Littlewood–Sobolev inequality, and the non-attainment of its optimal constant from
Tiantian Zhou and Yutian Lei, *"Distribution solutions of a static dispersion Schrödinger
equation"* (`arXiv:2607.05919`):

- `th1_ii_scaled`: scaled integral Liouville theorem showing that any positive
  $L^{q+1}(\mathbb{R}^3)$ solution of $u = c \mathcal{K}_a * u^q$ with $a, c, q > 0$
  satisfies $q > 5$, via the unified integral Pohozaev identity `pohozaev_coulomb_integral`.
- `th1_ii` and `th1`: Theorem `\ref{th1}`(ii) and the combined Theorem `\ref{th1}` combining
  the supersolution threshold $q > 3$ (`th1_i`) with the $L^{q+1}$ solution bound $q > 5$.
- `coulomb_hls_ineq`: the modified Coulomb Hardy–Littlewood–Sobolev inequality `\eqref{xin}`
  on $L^{6/5}(\mathbb{R}^3)$, deduced from the Riesz potential bound
  `TauCeti.exists_eLpNorm_rieszPotential_le`.
- `rem1_2_xin`: Remark `\ref{rem1.2}` showing that the optimal constant in `\eqref{xin}` is
  not achieved by any positive function in $L^{6/5}(\mathbb{R}^3)$, via the Euler–Lagrange
  equation and `th1_ii_scaled` at $q = 5$.

All results are proved under standard Lean axioms.

## Source correspondence

- Inequality `\eqref{xin}` (`20236.tex:240-242`): `coulomb_hls_ineq`.
- Theorem `\ref{th1}`(ii) (`20236.tex:328-329, 1967-2130`): `th1_ii_scaled`, `th1_ii`.
- Theorem `\ref{th1}` (`20236.tex:323-330`): `th1`.
- Remark `\ref{rem1.2}` (`20236.tex:336-338`): `rem1_2_xin`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Theorem `\ref{th1}`(ii) and Combined Theorem `\ref{th1}` -/

/-- Scaled integral Liouville theorem: if $a, c, q > 0$ and $u \in L^{q+1}(\mathbb{R}^3)$ is a
positive pointwise solution of $u(x) = c \int_{\mathbb{R}^3} \mathcal{K}_a(x - y) u(y)^q\,dy$,
then $q > 5$. -/
theorem th1_ii_scaled {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmeas : AEStronglyMeasurable u volume)
    (hpos : ∀ x, 0 < u x)
    (hint : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ q) volume)
    (heq : ∀ x, u x = c * ∫ y, coulombKernel a (x - y) * (u y) ^ q)
    (hu_mem : MemLp u (ENNReal.ofReal (q + 1)) volume) :
    5 < q := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (u y) ^ q
  have hf_pos : ∀ y, 0 < f y := fun y ↦ Real.rpow_pos_of_pos (hpos y) q
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ (hf_pos y).le
  have hf_meas : AEStronglyMeasurable f volume :=
    (Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hmeas
  have hu_fun : u = fun z ↦ c * ∫ y, coulombKernel a (z - y) * f y := funext heq
  have hu_grad : ∀ x, HasGradientAt u (c • ∫ y, f y • coulombGrad a (x - y)) x := fun x ↦ by
    rw [hu_fun]
    exact coulomb_hasGradientAt ha hf_nn hint x
  have hq1_pos : 0 < q + 1 := by linarith
  have huf_eq : ∀ x, u x * f x = (u x) ^ (q + 1) := fun x ↦ by
    dsimp only [f]
    rw [Real.rpow_add_one (hpos x).ne', mul_comm]
  have huf_int : Integrable (fun x ↦ u x * f x) volume := by
    have hp0 : ENNReal.ofReal (q + 1) ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le.mpr hq1_pos]
    have hnorm := hu_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    refine hnorm.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hq1_pos.le, Real.norm_of_nonneg (hpos x).le, huf_eq x]
  let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (u x) ^ (q + 1) / (q + 1)
  have hG_int : Integrable G volume := by
    refine (huf_int.div_const (q + 1)).congr (Eventually.of_forall fun x ↦ ?_)
    simp [G, huf_eq x]
  have hG_grad : ∀ x, HasGradientAt G (f x • (c • ∫ y, f y • coulombGrad a (x - y))) x := by
    intro x
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (q + 1) / (q + 1)) (f x) (u x) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (q + 1)) ((q + 1) * (u x) ^ ((q + 1) - 1)) (u x) :=
        Real.hasDerivAt_rpow_const (Or.inl (hpos x).ne')
      have h2 := h1.div_const (q + 1)
      have hval : (q + 1) * (u x) ^ (q + 1 - 1) / (q + 1) = f x := by
        simp only [f, add_sub_cancel_right]
        field_simp [hq1_pos.ne']
      rwa [hval] at h2
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := hpow.comp_hasFDerivAt x (hu_grad x).hasFDerivAt
    simpa only [G, map_smul, Function.comp_def] using hcomp
  have hpoh := pohozaev_coulomb_integral ha hc hf_meas hf_nn hint heq huf_int hG_int hG_grad
  have hG_int_eq : ∫ x, G x = (∫ x, u x * f x) / (q + 1) := by
    have hEq : (fun x ↦ G x) = fun x ↦ (u x * f x) / (q + 1) := funext fun x ↦ by
      simp [G, huf_eq x]
    rw [hEq, integral_div]
  rw [hG_int_eq] at hpoh
  have hrearr :
      ((q - 5) / (q + 1)) * ∫ x, u x * f x =
        (c / a) * ∫ x, ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y) := by
    have hne : q + 1 ≠ 0 := hq1_pos.ne'
    have h1 : (∫ x, u x * f x) + -6 * ((∫ x, u x * f x) / (q + 1)) =
        ((q - 5) / (q + 1)) * ∫ x, u x * f x := by
      field_simp [hne]
      ring
    linarith
  have hI_pos : 0 < ∫ x, u x * f x := by
    have hsupp : Function.support (fun x ↦ u x * f x) = Set.univ := by
      ext x
      simp [Function.mem_support, (hpos x).ne', (hf_pos x).ne']
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (mul_pos (hpos x) (hf_pos x)).le) huf_int,
      hsupp]
    exact pos_iff_ne_zero.mpr (isOpen_univ.measure_ne_zero volume Set.univ_nonempty)
  have hJ_pos : 0 < ∫ x, ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y) := by
    have hinner_int : ∀ x, Integrable (fun y ↦ Real.exp (-‖x - y‖ / a) * (f x * f y)) volume := by
      intro x
      have hdom : Integrable (fun y ↦ a * f x * (coulombKernel a (x - y) * f y)) volume :=
        (hint x).const_mul (a * f x)
      have hm : AEStronglyMeasurable (fun y ↦ Real.exp (-‖x - y‖ / a) * (f x * f y)) volume :=
        ((Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).norm.neg).div_const a)).aestronglyMeasurable).mul
          (aestronglyMeasurable_const.mul hf_meas)
      refine hdom.mono' hm (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf_nn x) (hf_nn y)))]
      have hexp := inv_mul_exp_le_coulombKernel ha (x - y)
      have h1 : Real.exp (-‖x - y‖ / a) ≤ a * coulombKernel a (x - y) := by
        have := mul_le_mul_of_nonneg_left hexp ha.le
        rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
      calc Real.exp (-‖x - y‖ / a) * (f x * f y)
          ≤ (a * coulombKernel a (x - y)) * (f x * f y) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg (hf_nn x) (hf_nn y))
        _ = a * f x * (coulombKernel a (x - y) * f y) := by ring
    have hinner_pos : ∀ x, 0 < ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y) := fun x ↦ by
      have hsupp : Function.support
          (fun y ↦ Real.exp (-‖x - y‖ / a) * (f x * f y)) = Set.univ := by
        ext y
        simp [Function.mem_support, (hf_pos x).ne', (hf_pos y).ne']
      rw [integral_pos_iff_support_of_nonneg
        (fun y ↦ (mul_pos (Real.exp_pos _) (mul_pos (hf_pos x) (hf_pos y))).le) (hinner_int x),
        hsupp]
      exact pos_iff_ne_zero.mpr (isOpen_univ.measure_ne_zero volume Set.univ_nonempty)
    have houter_int :
        Integrable (fun x ↦ ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y)) volume := by
      have hm_prod : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            Real.exp (-‖p.1 - p.2‖ / a) * (f p.1 * f p.2)) (volume.prod volume) :=
        ((Real.continuous_exp.comp
          (((continuous_fst.sub continuous_snd).norm.neg).div_const a)).aestronglyMeasurable).mul
          (hf_meas.comp_fst.mul hf_meas.comp_snd)
      have hm_outer : AEStronglyMeasurable
          (fun x ↦ ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y)) volume :=
        hm_prod.integral_prod_right'
      refine (huf_int.const_mul (a * c⁻¹)).mono' hm_outer (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hinner_pos x).le]
      have hle : ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y) ≤
          ∫ y, a * f x * (coulombKernel a (x - y) * f y) := by
        refine integral_mono (hinner_int x) ((hint x).const_mul (a * f x)) fun y ↦ ?_
        have hexp := inv_mul_exp_le_coulombKernel ha (x - y)
        have h1 : Real.exp (-‖x - y‖ / a) ≤ a * coulombKernel a (x - y) := by
          have := mul_le_mul_of_nonneg_left hexp ha.le
          rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at this
        calc Real.exp (-‖x - y‖ / a) * (f x * f y)
            ≤ (a * coulombKernel a (x - y)) * (f x * f y) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (hf_nn x) (hf_nn y))
          _ = a * f x * (coulombKernel a (x - y) * f y) := by ring
      calc ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y)
          ≤ ∫ y, a * f x * (coulombKernel a (x - y) * f y) := hle
        _ = a * f x * ∫ y, coulombKernel a (x - y) * f y := integral_const_mul _ _
        _ = a * c⁻¹ * (u x * f x) := by
            rw [heq x]
            dsimp only [f]
            field_simp [hc.ne']
    have hsupp : Function.support
        (fun x ↦ ∫ y, Real.exp (-‖x - y‖ / a) * (f x * f y)) = Set.univ := by
      ext x
      simp [Function.mem_support, (hinner_pos x).ne']
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hinner_pos x).le) houter_int, hsupp]
    exact pos_iff_ne_zero.mpr (isOpen_univ.measure_ne_zero volume Set.univ_nonempty)
  have hprod_pos : 0 < ((q - 5) / (q + 1)) * ∫ x, u x * f x := by
    rw [hrearr]
    exact mul_pos (div_pos hc ha) hJ_pos
  have hfrac_pos : 0 < (q - 5) / (q + 1) :=
    pos_of_mul_pos_left hprod_pos hI_pos.le
  have hsub_pos : 0 < q - 5 := (div_pos_iff_of_pos_right hq1_pos).mp hfrac_pos
  linarith

/-- Theorem `\ref{th1}`(ii): if the modified Coulomb integral equation `\eqref{A1}` has a
positive differentiable solution $u \in L^{q+1}(\mathbb{R}^3)$, then $q > 5$. -/
theorem th1_ii {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (_hu_diff : Differentiable ℝ u)
    (hu_mem : MemLp u (ENNReal.ofReal (q + 1)) volume) (hsol : IsIntegralSol a q u) :
    5 < q :=
  th1_ii_scaled ha zero_lt_one hq hsol.aestronglyMeasurable hsol.pos hsol.integrable
    (fun x ↦ by simpa using hsol.eq x) hu_mem

/-- Theorem `\ref{th1}` (Liouville theorem for `\eqref{A1}`):
(i) `\eqref{A1}` has a positive supersolution in $L^{\infty}_{\mathrm{loc}}(\mathbb{R}^3)$ if and
only if $q > 3$;
(ii) if `\eqref{A1}` has a positive differentiable solution $u \in L^{q+1}(\mathbb{R}^3)$, then
$q > 5$. -/
theorem th1 {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ((∃ u : EuclideanSpace ℝ (Fin 3) → ℝ, LocallyBoundedAE u ∧ IsIntegralSuperSol a q u) ↔
      3 < q) ∧
    (∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, Differentiable ℝ u →
      MemLp u (ENNReal.ofReal (q + 1)) volume → IsIntegralSol a q u → 5 < q) :=
  ⟨th1_i ha hq, fun _ hu_diff hu_mem hsol ↦ th1_ii ha hq hu_diff hu_mem hsol⟩

/-! ### Modified Coulomb Hardy–Littlewood–Sobolev Inequality `\eqref{xin}` -/

private theorem enorm_coulombKernel_mul_le_rpow {a : ℝ} (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    ‖coulombKernel a (x - y) * c‖ₑ ≤
      ‖x - y‖ₑ ^ (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) * ‖c‖ₑ := by
  have hfin : (2 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) = (-1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [hfin, eNorm_mul]
  by_cases hxy : x - y = 0
  · rw [hxy, eNorm_zero, ENNReal.zero_rpow_of_neg (by norm_num : (-1 : ℝ) < 0)]
    by_cases hc : c = 0
    · simp [hc]
    · rw [ENNReal.top_mul (eNorm_ne_zero.mpr hc)]
      exact le_top
  · refine mul_le_mul_of_nonneg_right ?_ zero_le
    have hk_le : coulombKernel a (x - y) ≤ ‖x - y‖⁻¹ :=
      coulombKernel_le_inv_norm ha hxy
    have hk_nn : 0 ≤ coulombKernel a (x - y) := coulombKernel_nonneg ha.le _
    rw [Real.eNorm_eq_ofReal hk_nn, ENNReal.rpow_neg_one, ← ofReal_norm,
      ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hxy)]
    exact ENNReal.ofReal_le_ofReal hk_le

/-- Modified Coulomb Hardy–Littlewood–Sobolev inequality `\eqref{xin}`: for every $a > 0$,
there exists $C > 0$ such that for all $f \in L^{6/5}(\mathbb{R}^3)$,
$(x, y) \mapsto \mathcal{K}_a(x - y) f(x) f(y)$ is integrable on $\mathbb{R}^3 \times \mathbb{R}^3$
and $\iint \mathcal{K}_a(x - y) f(x) f(y)\,dy\,dx \le C \|f\|_{L^{6/5}(\mathbb{R}^3)}^2$. -/
theorem coulomb_hls_ineq {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      MemLp f (ENNReal.ofReal (6 / 5)) volume →
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) (volume.prod volume) ∧
      ∫ x, ∫ y, coulombKernel a (x - y) * (f x * f y) ≤
        C * (eLpNorm f (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2 := by
  have hp_gt : (1 : ℝ≥0) < (6 / 5 : ℝ≥0) := by norm_num
  have hpq : ((6 : ℝ≥0) : ℝ)⁻¹ =
      ((6 / 5 : ℝ≥0) : ℝ)⁻¹ - (2 : ℝ) / Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le
    (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ) (μ := volume) (α := 2) (by norm_num : (0 : ℝ) < 2)
    hp_gt hpq
  refine ⟨max 1 (C₀ : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun f hf ↦ ?_⟩
  have hp_eq : ENNReal.ofReal (6 / 5) = ((6 / 5 : ℝ≥0) : ℝ≥0∞) := by
    rw [show (6 / 5 : ℝ) = ((6 / 5 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  have hriesz_le := hC₀ f
  rw [← hp_eq] at hriesz_le
  have hmeas_prod : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) (volume.prod volume) :=
    (((continuous_coulombKernel ha).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      (hf.aestronglyMeasurable.comp_fst.mul hf.aestronglyMeasurable.comp_snd)
  have hconj : Real.HolderConjugate (6 / 5 : ℝ) 6 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hriesz_meas : AEMeasurable (TauCeti.rieszPotential volume 2 f) volume :=
    TauCeti.aemeasurable_rieszPotential hf.aestronglyMeasurable.eNorm
  have hlint_le :
      ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
          ‖coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)‖ₑ ∂(volume.prod volume) ≤
        (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal (6 / 5)) volume ^ 2 := by
    rw [lintegral_prod _ hmeas_prod.eNorm]
    have hstep1 : ∀ x : EuclideanSpace ℝ (Fin 3),
        ∫⁻ y, ‖coulombKernel a (x - y) * (f x * f y)‖ₑ ≤
          ‖f x‖ₑ * TauCeti.rieszPotential volume 2 f x := fun x ↦ by
      have heq : (fun y ↦ ‖coulombKernel a (x - y) * (f x * f y)‖ₑ) =
          fun y ↦ ‖f x‖ₑ * ‖coulombKernel a (x - y) * f y‖ₑ := by
        ext y
        simp only [eNorm_mul]
        ring
      rw [heq, lintegral_const_mul' _ _ eNorm_ne_top]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [TauCeti.rieszPotential_def]
      exact lintegral_mono fun y ↦ enorm_coulombKernel_mul_le_rpow ha x y (f y)
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      hf.aestronglyMeasurable.eNorm hriesz_meas
    have hLp1 : (∫⁻ x, ‖f x‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) =
        eLpNorm f (ENNReal.ofReal (6 / 5)) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [ENNReal.ofReal_eq_zero])
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 / 5)]
    have hLp2 : (∫⁻ x, TauCeti.rieszPotential volume 2 f x ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) =
        eLpNorm (TauCeti.rieszPotential volume 2 f) ((6 : ℝ≥0) : ℝ≥0∞) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hriesz_meas.aestronglyMeasurable]
      simp only [ENNReal.coe_toReal, NNReal.coe_ofNat, eNorm_eq_self]
    calc ∫⁻ x, ∫⁻ y, ‖coulombKernel a (x - y) * (f x * f y)‖ₑ
        ≤ ∫⁻ x, ‖f x‖ₑ * TauCeti.rieszPotential volume 2 f x := lintegral_mono hstep1
      _ ≤ (∫⁻ x, ‖f x‖ₑ ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) *
            (∫⁻ x, TauCeti.rieszPotential volume 2 f x ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) := hholder
      _ = eLpNorm f (ENNReal.ofReal (6 / 5)) volume *
            eLpNorm (TauCeti.rieszPotential volume 2 f) ((6 : ℝ≥0) : ℝ≥0∞) volume := by
          rw [hLp1, hLp2]
      _ ≤ eLpNorm f (ENNReal.ofReal (6 / 5)) volume *
            ((C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal (6 / 5)) volume) :=
          mul_le_mul_of_nonneg_left hriesz_le zero_le
      _ = (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal (6 / 5)) volume ^ 2 := by
          rw [sq]; ring
  have hfin : (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal (6 / 5)) volume ^ 2 < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top hf.eLpNorm_lt_top)
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) (volume.prod volume) :=
    ⟨hmeas_prod, lt_of_le_of_lt hlint_le hfin⟩
  refine ⟨hint_prod, ?_⟩
  rw [← integral_prod _ hint_prod]
  have h1 : ∫ p, coulombKernel a (p.1 - p.2) * (f p.1 * f p.2) ∂(volume.prod volume) ≤
      ∫ p, ‖coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)‖ ∂(volume.prod volume) :=
    (Real.le_norm_self _).trans (norm_integral_le_integral_norm _)
  have h2 : ∫ p, ‖coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)‖ ∂(volume.prod volume) =
      (∫⁻ p, ‖coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)‖ₑ ∂(volume.prod volume)).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hmeas_prod]
  have h3 : (∫⁻ p, ‖coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)‖ₑ ∂(volume.prod volume)).toReal ≤
      ((C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal (6 / 5)) volume ^ 2).toReal :=
    ENNReal.toReal_mono hfin.ne hlint_le
  have h4 : ((C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal (6 / 5)) volume ^ 2).toReal =
      (C₀ : ℝ) * (eLpNorm f (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2 := by
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow]
  calc ∫ p, coulombKernel a (p.1 - p.2) * (f p.1 * f p.2) ∂(volume.prod volume)
      ≤ (C₀ : ℝ) * (eLpNorm f (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2 := by linarith
    _ ≤ max 1 (C₀ : ℝ) * (eLpNorm f (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-! ### Non-Attainment of the Optimal Constant in `\eqref{xin}` (Remark `\ref{rem1.2}`) -/

private theorem memLp_coulombKernel_six {a : ℝ} (ha : 0 < a) :
    MemLp (coulombKernel a) 6 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hmeas : AEStronglyMeasurable (coulombKernel a) volume :=
    (continuous_coulombKernel ha).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have h1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖coulombKernel a x‖ ^ (6 : ℝ))
      (closedBall 0 1) volume := by
    refine (integrableOn_const (C := (a⁻¹) ^ (6 : ℝ))
      (hs := measure_closedBall_lt_top.ne)).mono'
      ((hmeas.norm.aemeasurable.pow_const (6 : ℝ)).aestronglyMeasurable).restrict ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (coulombKernel_nonneg ha.le x)]
    exact Real.rpow_le_rpow (coulombKernel_nonneg ha.le x) (coulombKernel_le_inv ha x)
      (by norm_num)
  have h2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖coulombKernel a x‖ ^ (6 : ℝ))
      (closedBall 0 1)ᶜ volume := by
    have hpow : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ (-6 : ℝ))
        (closedBall 0 1)ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one,
        finrank_euclideanSpace_fin]
      norm_num
    refine hpow.mono'
      ((hmeas.norm.aemeasurable.pow_const (6 : ℝ)).aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      simp at hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (coulombKernel_nonneg ha.le x)]
    calc (coulombKernel a x) ^ (6 : ℝ)
        ≤ (‖x‖⁻¹) ^ (6 : ℝ) :=
          Real.rpow_le_rpow (coulombKernel_nonneg ha.le x) (coulombKernel_le_inv_norm ha hx0)
            (by norm_num)
      _ = ‖x‖ ^ (-6 : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_mul (norm_nonneg x)]
          norm_num
  exact integrableOn_univ.mp (by rw [← union_compl_self (closedBall 0 1)]; exact h1.union h2)

private theorem integrable_coulombKernel_mul_of_memLp {a : ℝ} (ha : 0 < a)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : MemLp f (ENNReal.ofReal (6 / 5)) volume)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun y ↦ coulombKernel a (x - y) * f y) volume := by
  have hK : MemLp (fun y ↦ coulombKernel a (x - y)) 6 volume :=
    (memLp_coulombKernel_six ha).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  have hp_eq : ENNReal.ofReal (6 / 5) = ((6 / 5 : ℝ≥0) : ℝ≥0∞) := by
    rw [show (6 / 5 : ℝ) = ((6 / 5 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  have htriple : ENNReal.HolderTriple (6 : ℝ≥0∞) (ENNReal.ofReal (6 / 5)) 1 := by
    rw [hp_eq, show (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) by norm_num,
      show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by norm_num,
      ENNReal.holderTriple_coe_iff one_ne_zero, ← NNReal.holderTriple_coe_iff]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  exact hK.integrable_mul hf

private theorem eLpNorm_six_fifths_sq_eq {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (6 / 5)) volume) :
    (eLpNorm g (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2 =
      (∫ x, |g x| ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
  have hp0 : ENNReal.ofReal (6 / 5) ≠ 0 := by simp [ENNReal.ofReal_eq_zero]
  have hnorm_int : Integrable (fun x ↦ |g x| ^ (6 / 5 : ℝ)) volume := by
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 / 5), Real.norm_eq_abs] using
      hg.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hJ_nn : 0 ≤ ∫ x, |g x| ^ (6 / 5 : ℝ) :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hlint : ∫⁻ x, ‖g x‖ₑ ^ (6 / 5 : ℝ) = ENNReal.ofReal (∫ x, |g x| ^ (6 / 5 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hnorm_int
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  have hbase : (eLpNorm g (ENNReal.ofReal (6 / 5)) volume).toReal =
      (∫ x, |g x| ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 / 5), hlint,
      show (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hJ_nn]
  rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul hJ_nn]
  norm_num

private theorem hasDerivAt_abs_rpow_six_fifths (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (6 / 5 : ℝ))
      (if 0 ≤ r then (6 / 5 : ℝ) * |r| ^ (1 / 5 : ℝ) else -((6 / 5 : ℝ) * |r| ^ (1 / 5 : ℝ)))
      r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)]
    have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ (6 / 5 : ℝ))
        ((6 / 5 : ℝ) * (-r) ^ ((6 / 5 : ℝ) - 1) * (-1)) r :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hr).ne')).comp r (hasDerivAt_neg r)
    have hval : (6 / 5 : ℝ) * (-r) ^ ((6 / 5 : ℝ) - 1) * (-1) =
        -((6 / 5 : ℝ) * |r| ^ (1 / 5 : ℝ)) := by
      rw [abs_of_neg hr]
      norm_num
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hr] with s hs
    rw [abs_of_neg hs]
  · simp only [le_refl, ↓reduceIte, abs_zero, Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0),
      mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have heq : (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ (6 / 5 : ℝ) - |0| ^ (6 / 5 : ℝ))) =
        fun t : ℝ ↦ t⁻¹ * |t| ^ (6 / 5 : ℝ) := by
      ext t
      simp [Real.zero_rpow (by norm_num : (6 / 5 : ℝ) ≠ 0)]
    rw [heq]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t| ^ (1 / 5 : ℝ)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hsplit : |t| ^ (6 / 5 : ℝ) = |t| * |t| ^ (1 / 5 : ℝ) := by
        conv_lhs => rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num]
        rw [Real.rpow_add (abs_pos.mpr ht0), Real.rpow_one]
      rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht0).ne', one_mul]
    · have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (1 / 5 : ℝ)) 0 :=
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).comp
          continuous_abs).continuousAt
      simpa [Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0)] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.le h]
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (6 / 5 : ℝ))
        ((6 / 5 : ℝ) * r ^ ((6 / 5 : ℝ) - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hval : (6 / 5 : ℝ) * r ^ ((6 / 5 : ℝ) - 1) = (6 / 5 : ℝ) * |r| ^ (1 / 5 : ℝ) := by
      rw [abs_of_pos hr]
      norm_num
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [abs_of_pos hs]

/-- Remark `\ref{rem1.2}` for `\eqref{xin}`: the optimal constant in the modified Coulomb
Hardy–Littlewood–Sobolev inequality `\eqref{xin}` is not achieved by any nonzero function
$f \in L^{6/5}(\mathbb{R}^3)$. -/
theorem rem1_2_xin {a : ℝ} (ha : 0 < a) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_mem : MemLp f (ENNReal.ofReal (6 / 5)) volume)
    (hf_ne : ¬ f =ᵐ[volume] 0)
    (hmax : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      MemLp g (ENNReal.ofReal (6 / 5)) volume →
      (∫ x, ∫ y, coulombKernel a (x - y) * (g x * g y)) *
        (eLpNorm f (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2 ≤
      (∫ x, ∫ y, coulombKernel a (x - y) * (f x * f y)) *
        (eLpNorm g (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2) :
    False := by
  obtain ⟨_, _, hHLS⟩ := coulomb_hls_ineq ha
  let f₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ |f x|
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal (6 / 5)) volume := by
    simpa only [f₁, Real.norm_eq_abs] using hf_mem.norm
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ abs_nonneg (f x)
  have hf₁_ne : ¬ f₁ =ᵐ[volume] 0 := by
    intro h0
    apply hf_ne
    filter_upwards [h0] with x hx
    exact abs_eq_zero.mp hx
  have heLp_eq : eLpNorm f₁ (ENNReal.ofReal (6 / 5)) volume =
      eLpNorm f (ENNReal.ofReal (6 / 5)) volume := by
    simpa only [f₁, Real.norm_eq_abs] using eLpNorm_norm f hf_mem.aestronglyMeasurable
  have hp0 : ENNReal.ofReal (6 / 5) ≠ 0 := by simp [ENNReal.ofReal_eq_zero]
  have hNf_pos : 0 < (eLpNorm f (ENNReal.ofReal (6 / 5)) volume).toReal := by
    refine ENNReal.toReal_pos ?_ hf_mem.eLpNorm_lt_top.ne
    rw [ne_eq, eLpNorm_eq_zero_iff hp0]
    exact hf_ne
  have hff_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel a (p.1 - p.2) * (f p.1 * f p.2)) (volume.prod volume) :=
    (hHLS f hf_mem).1
  have hf₁_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        coulombKernel a (p.1 - p.2) * (f₁ p.1 * f₁ p.2)) (volume.prod volume) :=
    (hHLS f₁ hf₁_mem).1
  have hI_le : ∫ x, ∫ y, coulombKernel a (x - y) * (f x * f y) ≤
      ∫ x, ∫ y, coulombKernel a (x - y) * (f₁ x * f₁ y) := by
    rw [← integral_prod _ hff_prod, ← integral_prod _ hf₁_prod]
    refine integral_mono hff_prod hf₁_prod fun p ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (coulombKernel_nonneg ha.le _)
    calc f p.1 * f p.2 ≤ |f p.1 * f p.2| := le_abs_self _
      _ = f₁ p.1 * f₁ p.2 := abs_mul _ _
  have hI_ge : ∫ x, ∫ y, coulombKernel a (x - y) * (f₁ x * f₁ y) ≤
      ∫ x, ∫ y, coulombKernel a (x - y) * (f x * f y) := by
    have hm := hmax f₁ hf₁_mem
    rw [heLp_eq] at hm
    exact le_of_mul_le_mul_right hm (sq_pos_of_pos hNf_pos)
  have hI_eq : ∫ x, ∫ y, coulombKernel a (x - y) * (f x * f y) =
      ∫ x, ∫ y, coulombKernel a (x - y) * (f₁ x * f₁ y) :=
    le_antisymm hI_le hI_ge
  have hmax₁ : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      MemLp g (ENNReal.ofReal (6 / 5)) volume →
      (∫ x, ∫ y, coulombKernel a (x - y) * (g x * g y)) *
        (eLpNorm f₁ (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2 ≤
      (∫ x, ∫ y, coulombKernel a (x - y) * (f₁ x * f₁ y)) *
        (eLpNorm g (ENNReal.ofReal (6 / 5)) volume).toReal ^ 2 := by
    intro g hg
    rw [heLp_eq, ← hI_eq]
    exact hmax g hg
  have hsupp_f₁_pos : 0 < volume (Function.support f₁) := by
    rw [pos_iff_ne_zero]
    intro h0
    exact hf₁_ne (ae_iff.mpr h0)
  let I_f : ℝ := ∫ x, ∫ y, coulombKernel a (x - y) * (f₁ x * f₁ y)
  let N_f : ℝ := (eLpNorm f₁ (ENNReal.ofReal (6 / 5)) volume).toReal
  let J₀ : ℝ := ∫ x, (f₁ x) ^ (6 / 5 : ℝ)
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ∫ y, coulombKernel a (x - y) * f₁ y
  have hf₁_meas : AEStronglyMeasurable f₁ volume := hf₁_mem.aestronglyMeasurable
  have hv_int : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * f₁ y) volume :=
    integrable_coulombKernel_mul_of_memLp ha hf₁_mem
  have hv_cont : Continuous v := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hgrad := coulomb_hasGradientAt (cStar := 1) ha hf₁_nn hv_int x
    have hfun : (fun z ↦ (1 : ℝ) * ∫ y, coulombKernel a (z - y) * f₁ y) = v := by
      ext z; simp [v]
    rw [hfun] at hgrad
    exact hgrad.hasFDerivAt.continuousAt
  have hv_pos : ∀ x, 0 < v x := fun x ↦ by
    have hsupp : Function.support (fun y ↦ coulombKernel a (x - y) * f₁ y) =
        Function.support f₁ := by
      ext y
      simp [Function.mem_support, (coulombKernel_pos ha _).ne']
    rw [integral_pos_iff_support_of_nonneg
      (fun y ↦ mul_nonneg (coulombKernel_nonneg ha.le _) (hf₁_nn y)) (hv_int x), hsupp]
    exact hsupp_f₁_pos
  have hf₁_rpow_int : Integrable (fun x ↦ (f₁ x) ^ (6 / 5 : ℝ)) volume := by
    refine (hf₁_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 / 5), Real.norm_of_nonneg (hf₁_nn x)]
  have hJ₀_pos : 0 < J₀ := by
    have hsupp : Function.support (fun x ↦ (f₁ x) ^ (6 / 5 : ℝ)) = Function.support f₁ := by
      ext x
      simp [Function.mem_support,
        Real.rpow_eq_zero (hf₁_nn x) (by norm_num : (6 / 5 : ℝ) ≠ 0)]
    rw [integral_pos_iff_support_of_nonneg
      (fun x ↦ Real.rpow_nonneg (hf₁_nn x) _) hf₁_rpow_int, hsupp]
    exact hsupp_f₁_pos
  have hN_sq : N_f ^ 2 = J₀ ^ (5 / 3 : ℝ) := by
    have h := eLpNorm_six_fifths_sq_eq hf₁_mem
    have heq : (fun x ↦ |f₁ x| ^ (6 / 5 : ℝ)) = fun x ↦ (f₁ x) ^ (6 / 5 : ℝ) :=
      funext fun x ↦ by rw [abs_of_nonneg (hf₁_nn x)]
    simpa [N_f, J₀, heq] using h
  have hI_f_pos : 0 < I_f := by
    have hout : Integrable (fun x ↦ ∫ y, coulombKernel a (x - y) * (f₁ x * f₁ y)) volume :=
      hf₁_prod.integral_prod_left
    have hpt : ∀ x, ∫ y, coulombKernel a (x - y) * (f₁ x * f₁ y) = f₁ x * v x := fun x ↦ by
      have heq : (fun y ↦ coulombKernel a (x - y) * (f₁ x * f₁ y)) =
          fun y ↦ f₁ x * (coulombKernel a (x - y) * f₁ y) := funext fun y ↦ by ring
      rw [heq, integral_const_mul]
    have hsupp : Function.support
        (fun x ↦ ∫ y, coulombKernel a (x - y) * (f₁ x * f₁ y)) = Function.support f₁ := by
      ext x
      simp [Function.mem_support, hpt x, (hv_pos x).ne']
    rw [integral_pos_iff_support_of_nonneg
      (fun x ↦ by rw [hpt x]; exact mul_nonneg (hf₁_nn x) (hv_pos x).le) hout, hsupp]
    exact hsupp_f₁_pos
  let c₀ : ℝ := I_f / J₀
  have hc₀_pos : 0 < c₀ := div_pos hI_f_pos hJ₀_pos
  -- Euler–Lagrange variational identity on every bounded measurable set `s`
  have hEL : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet s → Bornology.IsBounded s →
      ∫ x in s, v x = c₀ * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ) := by
    intro s hs_meas hs_bdd
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
    have hs_vol : volume s < ⊤ := hs_bdd.measure_lt_top
    have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hφ_le_one : ∀ x, φ x ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ s <;> simp [φ, hx]
    have hφ_meas : AEStronglyMeasurable φ volume :=
      aestronglyMeasurable_const.indicator hs_meas
    have hφ_mem : MemLp φ (ENNReal.ofReal (6 / 5)) volume :=
      memLp_indicator_const (ENNReal.ofReal (6 / 5)) hs_meas.nullMeasurableSet (1 : ℝ)
        (Or.inr hs_vol.ne)
    have hφ_int : Integrable φ volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hs_vol.ne)).integrable_indicator hs_meas
    -- Product integrability of all four cross terms via `f₁ + φ ∈ L^{6/5}`
    have hsum_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          coulombKernel a (p.1 - p.2) * ((f₁ p.1 + φ p.1) * (f₁ p.2 + φ p.2)))
        (volume.prod volume) := (hHLS (f₁ + φ) (hf₁_mem.add hφ_mem)).1
    have hK_meas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          coulombKernel a (p.1 - p.2)) (volume.prod volume) :=
      ((continuous_coulombKernel ha).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    have hfp_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          coulombKernel a (p.1 - p.2) * (f₁ p.1 * φ p.2)) (volume.prod volume) := by
      refine hsum_prod.mono' (hK_meas.mul (hf₁_meas.comp_fst.mul hφ_meas.comp_snd))
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (coulombKernel_nonneg ha.le _)
        (mul_nonneg (hf₁_nn _) (hφ_nn _)))]
      refine mul_le_mul_of_nonneg_left ?_ (coulombKernel_nonneg ha.le _)
      nlinarith [hf₁_nn p.1, hf₁_nn p.2, hφ_nn p.1, hφ_nn p.2]
    have hpf_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          coulombKernel a (p.1 - p.2) * (φ p.1 * f₁ p.2)) (volume.prod volume) := by
      refine hsum_prod.mono' (hK_meas.mul (hφ_meas.comp_fst.mul hf₁_meas.comp_snd))
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (coulombKernel_nonneg ha.le _)
        (mul_nonneg (hφ_nn _) (hf₁_nn _)))]
      refine mul_le_mul_of_nonneg_left ?_ (coulombKernel_nonneg ha.le _)
      nlinarith [hf₁_nn p.1, hf₁_nn p.2, hφ_nn p.1, hφ_nn p.2]
    have hpp_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          coulombKernel a (p.1 - p.2) * (φ p.1 * φ p.2)) (volume.prod volume) := by
      refine hsum_prod.mono' (hK_meas.mul (hφ_meas.comp_fst.mul hφ_meas.comp_snd))
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (coulombKernel_nonneg ha.le _)
        (mul_nonneg (hφ_nn _) (hφ_nn _)))]
      refine mul_le_mul_of_nonneg_left ?_ (coulombKernel_nonneg ha.le _)
      nlinarith [hf₁_nn p.1, hf₁_nn p.2, hφ_nn p.1, hφ_nn p.2]
    have hcross_eq :
        (∫ p, coulombKernel a (p.1 - p.2) * (f₁ p.1 * φ p.2) ∂(volume.prod volume)) =
          ∫ p, coulombKernel a (p.1 - p.2) * (φ p.1 * f₁ p.2) ∂(volume.prod volume) := by
      rw [integral_prod _ hfp_prod, integral_prod_symm _ hpf_prod]
      refine integral_congr_ae (Eventually.of_forall fun x ↦
        integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
      dsimp only
      rw [coulombKernel_sub_comm a x y]
      ring
    have hcross_val :
        (∫ p, coulombKernel a (p.1 - p.2) * (φ p.1 * f₁ p.2) ∂(volume.prod volume)) =
          ∫ x in s, v x := by
      rw [integral_prod _ hpf_prod]
      have h1 : (fun x ↦ ∫ y, coulombKernel a (x - y) * (φ x * f₁ y)) =
          s.indicator v := by
        ext x
        by_cases hx : x ∈ s
        · simp [φ, hx, v]
        · simp [φ, hx]
      rw [h1, integral_indicator hs_meas]
    let Q : ℝ → ℝ := fun t ↦
      ∫ x, ∫ y, coulombKernel a (x - y) * ((f₁ x + t * φ x) * (f₁ y + t * φ y))
    let J : ℝ → ℝ := fun t ↦ ∫ x, |f₁ x + t * φ x| ^ (6 / 5 : ℝ)
    let Φ : ℝ → ℝ := fun t ↦ Q t * N_f ^ 2 - I_f * (J t) ^ (5 / 3 : ℝ)
    have hQ_poly : ∀ t : ℝ, Q t =
        I_f + (2 * ∫ x in s, v x) * t +
          (∫ p, coulombKernel a (p.1 - p.2) * (φ p.1 * φ p.2) ∂(volume.prod volume)) * t ^ 2 := by
      intro t
      have hgt : MemLp (fun x ↦ f₁ x + t * φ x) (ENNReal.ofReal (6 / 5)) volume :=
        hf₁_mem.add (hφ_mem.const_mul t)
      have hgt_prod := (hHLS _ hgt).1
      rw [show Q t = ∫ p, coulombKernel a (p.1 - p.2) *
          ((f₁ p.1 + t * φ p.1) * (f₁ p.2 + t * φ p.2))
          ∂(volume.prod volume) from (integral_prod _ hgt_prod).symm]
      let g0 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun p ↦ coulombKernel a (p.1 - p.2) * (f₁ p.1 * f₁ p.2)
      let g1 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun p ↦ t * (coulombKernel a (p.1 - p.2) * (f₁ p.1 * φ p.2))
      let g2 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun p ↦ t * (coulombKernel a (p.1 - p.2) * (φ p.1 * f₁ p.2))
      let g3 : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
        fun p ↦ t ^ 2 * (coulombKernel a (p.1 - p.2) * (φ p.1 * φ p.2))
      have hg0 : Integrable g0 (volume.prod volume) := hf₁_prod
      have hg1 : Integrable g1 (volume.prod volume) := hfp_prod.const_mul t
      have hg2 : Integrable g2 (volume.prod volume) := hpf_prod.const_mul t
      have hg3 : Integrable g3 (volume.prod volume) := hpp_prod.const_mul (t ^ 2)
      have hexp : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          coulombKernel a (p.1 - p.2) * ((f₁ p.1 + t * φ p.1) * (f₁ p.2 + t * φ p.2))) =
          fun p ↦ (g0 + g1 + g2) p + g3 p := by
        ext p; dsimp only [g0, g1, g2, g3, Pi.add_apply]; ring
      rw [hexp, integral_add ((hg0.add hg1).add hg2) hg3]
      have h012 : ∫ p, (g0 + g1 + g2) p ∂(volume.prod volume) =
          (∫ p, (g0 + g1) p ∂(volume.prod volume)) + ∫ p, g2 p ∂(volume.prod volume) :=
        integral_add (hg0.add hg1) hg2
      have h01 : ∫ p, (g0 + g1) p ∂(volume.prod volume) =
          (∫ p, g0 p ∂(volume.prod volume)) + ∫ p, g1 p ∂(volume.prod volume) :=
        integral_add hg0 hg1
      rw [h012, h01]
      dsimp only [g0, g1, g2, g3]
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_prod _ hf₁_prod, hcross_eq, hcross_val]
      dsimp only [I_f]
      ring
    have hQ_deriv : HasDerivAt Q (2 * ∫ x in s, v x) 0 := by
      have hfun : Q = fun t : ℝ ↦
          I_f + (2 * ∫ x in s, v x) * t +
            (∫ p, coulombKernel a (p.1 - p.2) * (φ p.1 * φ p.2) ∂(volume.prod volume)) * t ^ 2 :=
        funext hQ_poly
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ ↦ I_f + (2 * ∫ x in s, v x) * t)
          (2 * ∫ x in s, v x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ∫ x in s, v x)).const_add I_f
      have h2 : HasDerivAt (fun t : ℝ ↦
          (∫ p, coulombKernel a (p.1 - p.2) * (φ p.1 * φ p.2) ∂(volume.prod volume)) * t ^ 2)
          0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul
          (∫ p, coulombKernel a (p.1 - p.2) * (φ p.1 * φ p.2) ∂(volume.prod volume))
      simpa using h1.fun_add h2
    -- Differentiate `J(t) = ∫ |f₁ x + t * φ x|^(6/5)` at `t = 0`
    let F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ |f₁ x + t * φ x| ^ (6 / 5 : ℝ)
    let F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦
      (if 0 ≤ f₁ x + t * φ x then (6 / 5 : ℝ) * |f₁ x + t * φ x| ^ (1 / 5 : ℝ)
        else -((6 / 5 : ℝ) * |f₁ x + t * φ x| ^ (1 / 5 : ℝ))) * φ x
    let bound : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      (6 / 5 : ℝ) * (f₁ x + 1) ^ (1 / 5 : ℝ) * φ x
    have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
      Eventually.of_forall fun t ↦
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 6 / 5)).comp
          continuous_abs).comp_aestronglyMeasurable (hf₁_meas.add (hφ_meas.const_mul t))
    have hF0_int : Integrable (F 0) volume := by
      refine hf₁_rpow_int.congr (Eventually.of_forall fun x ↦ ?_)
      simp [F, abs_of_nonneg (hf₁_nn x)]
    have hF'0_eq : ∀ x, F' 0 x = (6 / 5 : ℝ) * (f₁ x) ^ (1 / 5 : ℝ) * φ x := fun x ↦ by
      simp [F', hf₁_nn x, abs_of_nonneg (hf₁_nn x)]
    have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
      rw [show F' 0 = fun x ↦ (6 / 5 : ℝ) * (f₁ x) ^ (1 / 5 : ℝ) * φ x from funext hF'0_eq]
      exact (((Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 1 / 5)).comp_aestronglyMeasurable hf₁_meas).const_mul _).mul
        hφ_meas
    have hbound_int : Integrable bound volume := by
      have hdom : Integrable (fun x ↦ (6 / 5 : ℝ) * (2 * φ x + 2 * (f₁ x) ^ (6 / 5 : ℝ))) volume :=
        ((hφ_int.const_mul 2).add (hf₁_rpow_int.const_mul 2)).const_mul (6 / 5 : ℝ)
      have hbm : AEStronglyMeasurable bound volume :=
        (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).comp_aestronglyMeasurable
          (hf₁_meas.add aestronglyMeasurable_const)).const_mul _).mul hφ_meas
      refine hdom.mono' hbm (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (by linarith [hf₁_nn x]) _)) (hφ_nn x))]
      have hle_pt : (f₁ x + 1) ^ (1 / 5 : ℝ) * φ x ≤ 2 * φ x + 2 * (f₁ x) ^ (6 / 5 : ℝ) := by
        have hr_nn : 0 ≤ (f₁ x + 1) ^ (1 / 5 : ℝ) :=
          Real.rpow_nonneg (by linarith [hf₁_nn x]) _
        by_cases hx1 : f₁ x ≤ 1
        · have h1 : (f₁ x + 1) ^ (1 / 5 : ℝ) ≤ 2 := by
            calc (f₁ x + 1) ^ (1 / 5 : ℝ)
                ≤ (2 : ℝ) ^ (1 / 5 : ℝ) :=
                  Real.rpow_le_rpow (by linarith [hf₁_nn x]) (by linarith) (by norm_num)
              _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have h2 : 0 ≤ 2 * (f₁ x) ^ (6 / 5 : ℝ) :=
            mul_nonneg (by norm_num) (Real.rpow_nonneg (hf₁_nn x) _)
          nlinarith [hφ_nn x]
        · push Not at hx1
          have h1 : (f₁ x + 1) ^ (1 / 5 : ℝ) ≤ 2 * (f₁ x) ^ (6 / 5 : ℝ) := by
            calc (f₁ x + 1) ^ (1 / 5 : ℝ)
                ≤ (2 * f₁ x) ^ (1 / 5 : ℝ) :=
                  Real.rpow_le_rpow (by linarith [hf₁_nn x]) (by linarith) (by norm_num)
              _ ≤ (2 * f₁ x) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = 2 * (f₁ x) ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]
              _ ≤ 2 * (f₁ x) ^ (6 / 5 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)) (by norm_num)
          have h2 : 0 ≤ 2 * φ x := mul_nonneg (by norm_num) (hφ_nn x)
          nlinarith [hφ_nn x, hφ_le_one x, hr_nn]
      calc (6 / 5 : ℝ) * (f₁ x + 1) ^ (1 / 5 : ℝ) * φ x
          = (6 / 5 : ℝ) * ((f₁ x + 1) ^ (1 / 5 : ℝ) * φ x) := by ring
        _ ≤ (6 / 5 : ℝ) * (2 * φ x + 2 * (f₁ x) ^ (6 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_pt (by norm_num)
    have hF_bound : ∀ᵐ x ∂volume, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := by
      refine Eventually.of_forall fun x t ht ↦ ?_
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      have habs_F' : ‖F' t x‖ = (6 / 5 : ℝ) * |f₁ x + t * φ x| ^ (1 / 5 : ℝ) * φ x := by
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn x)]
        split_ifs <;>
          simp [abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5)
            (Real.rpow_nonneg (abs_nonneg _) _))]
      rw [habs_F']
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hφ_nn x)
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      calc |f₁ x + t * φ x|
          ≤ |f₁ x| + |t * φ x| := abs_add_le _ _
        _ = f₁ x + |t| * φ x := by
            rw [abs_of_nonneg (hf₁_nn x), abs_mul, abs_of_nonneg (hφ_nn x)]
        _ ≤ f₁ x + 1 * 1 := by
            linarith [mul_le_mul ht.le (hφ_le_one x) (hφ_nn x) zero_le_one]
        _ = f₁ x + 1 := by ring
    have hF_deriv :
        ∀ᵐ x ∂volume, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (fun t ↦ F t x) (F' t x) t := by
      refine Eventually.of_forall fun x t _ ↦ ?_
      have hlin : HasDerivAt (fun s : ℝ ↦ f₁ x + s * φ x) (φ x) t := by
        simpa using ((hasDerivAt_id t).mul_const (φ x)).const_add (f₁ x)
      exact (hasDerivAt_abs_rpow_six_fifths (f₁ x + t * φ x)).comp t hlin
    have hJ_deriv : HasDerivAt J ((6 / 5 : ℝ) * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ)) 0 := by
      have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (ball_mem_nhds (0 : ℝ) zero_lt_one)
        hF_meas hF0_int hF'0_meas hF_bound hbound_int hF_deriv).2
      have hval : ∫ x, F' 0 x = (6 / 5 : ℝ) * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ) := by
        have h1 : (fun x ↦ F' 0 x) =
            fun x ↦ (6 / 5 : ℝ) * s.indicator (fun y ↦ (f₁ y) ^ (1 / 5 : ℝ)) x := by
          ext x
          rw [hF'0_eq x]
          by_cases hx : x ∈ s <;> simp [φ, hx]
        rw [h1, integral_const_mul, integral_indicator hs_meas]
      rwa [hval] at h
    have hJ0 : J 0 = J₀ := by
      dsimp only [J, J₀]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [abs_of_nonneg (hf₁_nn x)]
    have hpow_deriv : HasDerivAt (fun t : ℝ ↦ (J t) ^ (5 / 3 : ℝ))
        (2 * J₀ ^ (2 / 3 : ℝ) * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ)) 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r ^ (5 / 3 : ℝ))
          ((5 / 3 : ℝ) * J₀ ^ ((5 / 3 : ℝ) - 1)) (J 0) := by
        rw [hJ0]
        exact Real.hasDerivAt_rpow_const (Or.inl hJ₀_pos.ne')
      have hcomp : HasDerivAt (fun t : ℝ ↦ (J t) ^ (5 / 3 : ℝ))
          (((5 / 3 : ℝ) * J₀ ^ ((5 / 3 : ℝ) - 1)) *
            ((6 / 5 : ℝ) * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ))) 0 :=
        h1.comp 0 hJ_deriv
      have hval : ((5 / 3 : ℝ) * J₀ ^ ((5 / 3 : ℝ) - 1)) *
          ((6 / 5 : ℝ) * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ)) =
          2 * J₀ ^ (2 / 3 : ℝ) * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ) := by
        norm_num
        ring
      rwa [hval] at hcomp
    have hΦ_deriv : HasDerivAt Φ
        (2 * (∫ x in s, v x) * N_f ^ 2 -
          I_f * (2 * J₀ ^ (2 / 3 : ℝ) * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ))) 0 :=
      (hQ_deriv.mul_const (N_f ^ 2)).sub (hpow_deriv.const_mul I_f)
    have hΦ_max : IsLocalMax Φ 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have hΦ0 : Φ 0 = 0 := by
        dsimp only [Φ]
        rw [hQ_poly 0, hJ0, ← hN_sq]
        ring
      rw [hΦ0]
      have hgt : MemLp (fun x ↦ f₁ x + t * φ x) (ENNReal.ofReal (6 / 5)) volume :=
        hf₁_mem.add (hφ_mem.const_mul t)
      have hle := hmax₁ _ hgt
      rw [eLpNorm_six_fifths_sq_eq hgt] at hle
      dsimp only [Φ, Q, J, N_f, I_f]
      linarith
    have hzero := hΦ_max.hasDerivAt_eq_zero hΦ_deriv
    have hJ_split : J₀ ^ (5 / 3 : ℝ) = J₀ ^ (2 / 3 : ℝ) * J₀ := by
      rw [← Real.rpow_add_one hJ₀_pos.ne']
      norm_num
    rw [hN_sq, hJ_split] at hzero
    have hfac_pos : 0 < 2 * J₀ ^ (2 / 3 : ℝ) := by positivity
    have hmul_eq : (2 * J₀ ^ (2 / 3 : ℝ)) * (J₀ * ∫ x in s, v x) =
        (2 * J₀ ^ (2 / 3 : ℝ)) * (I_f * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ)) := by linarith
    have heq_J : J₀ * ∫ x in s, v x = I_f * ∫ x in s, (f₁ x) ^ (1 / 5 : ℝ) :=
      mul_left_cancel₀ hfac_pos.ne' hmul_eq
    dsimp only [c₀]
    field_simp [hJ₀_pos.ne']
    linarith
  -- Deduce `v x = c₀ * (f₁ x) ^ (1/5)` a.e.
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ v x - c₀ * (f₁ x) ^ (1 / 5 : ℝ)
  have hw_meas : AEStronglyMeasurable w volume :=
    hv_cont.aestronglyMeasurable.sub
      (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).comp_aestronglyMeasurable
        hf₁_meas).const_mul c₀)
  let w₀ : EuclideanSpace ℝ (Fin 3) → ℝ := hw_meas.mk w
  have hw₀_meas : Measurable w₀ := hw_meas.stronglyMeasurable_mk.measurable
  have hw_ae : w =ᵐ[volume] w₀ := hw_meas.ae_eq_mk
  have hw_int_on : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), Bornology.IsBounded s →
      IntegrableOn w s volume := fun s hs_bdd ↦ by
    obtain ⟨R, hR⟩ := hs_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    have hv_on : IntegrableOn v s volume :=
      (hv_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)).mono_set hR
    have hf15_on : IntegrableOn (fun x ↦ (f₁ x) ^ (1 / 5 : ℝ)) s volume := by
      have hdom : IntegrableOn (fun x ↦ (1 : ℝ) + (f₁ x) ^ (6 / 5 : ℝ)) s volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := hs_bdd.measure_lt_top.ne)).add
          hf₁_rpow_int.integrableOn
      refine hdom.mono'
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).comp_aestronglyMeasurable
          hf₁_meas).restrict (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf₁_nn x) _)]
      by_cases hx1 : f₁ x ≤ 1
      · have h1 : (f₁ x) ^ (1 / 5 : ℝ) ≤ 1 := by
          calc (f₁ x) ^ (1 / 5 : ℝ)
              ≤ (1 : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (hf₁_nn x) hx1 (by norm_num)
            _ = 1 := Real.one_rpow _
        linarith [Real.rpow_nonneg (hf₁_nn x) (6 / 5 : ℝ)]
      · push Not at hx1
        have h1 : (f₁ x) ^ (1 / 5 : ℝ) ≤ (f₁ x) ^ (6 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
        linarith
    exact hv_on.sub (hf15_on.const_mul c₀)
  have hw₀_int_zero : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet s →
      Bornology.IsBounded s → ∫ x in s, w₀ x = 0 := fun s hs_meas hs_bdd ↦ by
    have hcongr : ∫ x in s, w₀ x = ∫ x in s, w x :=
      setIntegral_congr_ae hs_meas (hw_ae.symm.mono fun x hx _ ↦ hx)
    rw [hcongr]
    obtain ⟨R, hR⟩ := hs_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    have hv_on : IntegrableOn v s volume :=
      (hv_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)).mono_set hR
    have hcf_on : IntegrableOn (fun x ↦ c₀ * (f₁ x) ^ (1 / 5 : ℝ)) s volume := by
      have := (hw_int_on s hs_bdd).sub hv_on
      refine this.neg.congr_fun (fun x _ ↦ ?_) hs_meas
      simp [w]
    rw [integral_sub hv_on hcf_on, integral_const_mul, hEL s hs_meas hs_bdd, sub_self]
  have hw₀_zero : ∀ᵐ x ∂volume, w₀ x = 0 := by
    have hball : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) n → w₀ x = 0 := by
      intro n
      have hpos_ae : ∀ᵐ x ∂volume, x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) n → w₀ x ≤ 0 := by
        let s₁ := ball (0 : EuclideanSpace ℝ (Fin 3)) n ∩ {x | 0 < w₀ x}
        have hs₁_meas : MeasurableSet s₁ :=
          measurableSet_ball.inter (measurableSet_lt measurable_const hw₀_meas)
        have hs₁_bdd : Bornology.IsBounded s₁ := isBounded_ball.subset Set.inter_subset_left
        have hs₁_int : IntegrableOn w₀ s₁ volume :=
          (hw_int_on s₁ hs₁_bdd).congr hw_ae.restrict
        have hzero_s₁ : ∫ x in s₁, w₀ x = 0 := hw₀_int_zero s₁ hs₁_meas hs₁_bdd
        have hnn_s₁ : 0 ≤ᵐ[volume.restrict s₁] w₀ := by
          filter_upwards [ae_restrict_mem hs₁_meas] with x hx
          exact hx.2.le
        have hres : ∀ᵐ x ∂(volume.restrict s₁), w₀ x = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hnn_s₁ hs₁_int).mp hzero_s₁
        rw [ae_restrict_iff' hs₁_meas] at hres
        filter_upwards [hres] with x hx hxb
        by_contra hlt
        push Not at hlt
        exact hlt.ne' (hx ⟨hxb, hlt⟩)
      have hneg_ae : ∀ᵐ x ∂volume, x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) n → 0 ≤ w₀ x := by
        let s₂ := ball (0 : EuclideanSpace ℝ (Fin 3)) n ∩ {x | w₀ x < 0}
        have hs₂_meas : MeasurableSet s₂ :=
          measurableSet_ball.inter (measurableSet_lt hw₀_meas measurable_const)
        have hs₂_bdd : Bornology.IsBounded s₂ := isBounded_ball.subset Set.inter_subset_left
        have hs₂_int : IntegrableOn (fun x ↦ -w₀ x) s₂ volume :=
          ((hw_int_on s₂ hs₂_bdd).congr hw_ae.restrict).neg
        have hzero_s₂ : ∫ x in s₂, -w₀ x = 0 := by
          rw [integral_neg, hw₀_int_zero s₂ hs₂_meas hs₂_bdd, neg_zero]
        have hnn_s₂ : 0 ≤ᵐ[volume.restrict s₂] (fun x ↦ -w₀ x) := by
          filter_upwards [ae_restrict_mem hs₂_meas] with x hx
          exact neg_nonneg.mpr hx.2.le
        have hres : ∀ᵐ x ∂(volume.restrict s₂), -w₀ x = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hnn_s₂ hs₂_int).mp hzero_s₂
        rw [ae_restrict_iff' hs₂_meas] at hres
        filter_upwards [hres] with x hx hxb
        by_contra hlt
        push Not at hlt
        have h0 : -w₀ x = 0 := hx ⟨hxb, hlt⟩
        linarith
      filter_upwards [hpos_ae, hneg_ae] with x h1 h2 hxb
      exact le_antisymm (h1 hxb) (h2 hxb)
    rw [← ae_all_iff] at hball
    filter_upwards [hball] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact hx n (by simpa [mem_ball_zero_iff] using hn)
  have hv_ae : ∀ᵐ x ∂volume, v x = c₀ * (f₁ x) ^ (1 / 5 : ℝ) := by
    filter_upwards [hw_ae, hw₀_zero] with x h1 h2
    have : w x = 0 := h1.trans h2
    dsimp only [w] at this
    linarith
  -- Construct `u(x) = c₀⁻¹ * v(x)` satisfying the scaled integral equation at `q = 5`
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ c₀⁻¹ * v x
  have hu_meas : AEStronglyMeasurable u volume :=
    (hv_cont.const_mul c₀⁻¹).aestronglyMeasurable
  have hu_pos : ∀ x, 0 < u x := fun x ↦ mul_pos (inv_pos.mpr hc₀_pos) (hv_pos x)
  have hu_ae_f : ∀ᵐ x ∂volume, u x = (f₁ x) ^ (1 / 5 : ℝ) := by
    filter_upwards [hv_ae] with x hx
    dsimp only [u]
    rw [hx, ← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
  have hu5_ae_f : ∀ᵐ y ∂volume, (u y) ^ (5 : ℝ) = f₁ y := by
    filter_upwards [hu_ae_f] with y hy
    rw [hy, ← Real.rpow_mul (hf₁_nn y)]
    norm_num
  have hu_int : ∀ x, Integrable (fun y ↦ coulombKernel a (x - y) * (u y) ^ (5 : ℝ)) volume := by
    intro x
    refine (hv_int x).congr ?_
    filter_upwards [hu5_ae_f] with y hy
    rw [hy]
  have hu_eq : ∀ x, u x = c₀⁻¹ * ∫ y, coulombKernel a (x - y) * (u y) ^ (5 : ℝ) := by
    intro x
    dsimp only [u, v]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hu5_ae_f] with y hy
    rw [hy]
  have hu_mem : MemLp u (ENNReal.ofReal ((5 : ℝ) + 1)) volume := by
    rw [show ((5 : ℝ) + 1) = (6 : ℝ) by norm_num,
      show ENNReal.ofReal (6 : ℝ) = (6 : ℝ≥0∞) by norm_num,
      ← integrable_norm_rpow_iff hu_meas (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    refine hf₁_rpow_int.congr ?_
    filter_upwards [hu_ae_f] with x hx
    rw [Real.norm_of_nonneg (hu_pos x).le, hx, ← Real.rpow_mul (hf₁_nn x)]
    norm_num
  have h5lt5 : (5 : ℝ) < 5 :=
    th1_ii_scaled ha (inv_pos.mpr hc₀_pos) (by norm_num : (0 : ℝ) < 5)
      hu_meas hu_pos hu_int hu_eq hu_mem
  exact lt_irrefl _ h5lt5

end Papers.arxiv_2607_05919

end
